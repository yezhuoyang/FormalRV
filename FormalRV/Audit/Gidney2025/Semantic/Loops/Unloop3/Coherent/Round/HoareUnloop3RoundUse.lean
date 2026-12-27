import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3HalfBRow
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareVentFullRow
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs

/-!
# Round's callee rows read by a caller

This module reads the round's callee rows from their parsed rows only. The coherent half rows (`ha_blockAt`,
`hb_blockAt`) act on the pair of any two of their members (`rowA_members`, `rowB_members`); the vent's
full-register row (`HoareVentFull.blockAt`) acts on the pair of any two labels carrying its record word,
multiplying by the two signs (`rowV_members`). No callee body is read.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values)
open HoareUnloop3StepCells (bandWidth)
open HoareAddNoCarryCoherent (recs mem_recs)
open scoped BigOperators ComplexOrder

/-- The caller context at one amplitude table. -/
def ampCtxA (c : Ctx) (g : Nat → ℂ) : Ctx := { c with amps := ("α", g) :: c.amps }

theorem ampCtxA_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (g : Nat → ℂ) : ∀ s, (ampCtxA c g).lookupVar s = (v s : ℂ) := hv

theorem ampCtxA_amp (c : Ctx) (g : Nat → ℂ) (n : Nat) :
    (ampCtxA c g).lookupAmp "α" n = g n := by
  simp [ampCtxA, Ctx.lookupAmp]

theorem ampCtxA_arr (c : Ctx) (g : Nat → ℂ) (nm : String) (n : Nat) :
    (ampCtxA c g).lookupArr nm n = c.lookupArr nm n := rfl

/-! ### HalfA on its members -/

noncomputable def vInA (v : String → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
  ∑ p ∈ hIdx v, (LinearMap.proj (hEnc v p)).smulRight
    (f_to_vec (v "dim") (hLab v p.1 p.2.1 p.2.2 0))

noncomputable def vOutA (v : String → Nat) (tanf : Nat → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
  ∑ p ∈ hIdx v, (LinearMap.proj (hEnc v p)).smulRight
    (f_to_vec (v "dim") (hLab v p.1 p.2.1 p.2.2 (accN v tanf p.2.1 p.2.2 (v "W3b"))))

theorem vInA_apply (v : String → Nat) (g : Nat → ℂ) :
    vInA v g = ∑ p ∈ hIdx v, g (hEnc v p) • f_to_vec (v "dim") (hLab v p.1 p.2.1 p.2.2 0) := by
  simp [vInA, LinearMap.sum_apply]

theorem vOutA_apply (v : String → Nat) (tanf : Nat → Nat) (g : Nat → ℂ) :
    vOutA v tanf g = ∑ p ∈ hIdx v, g (hEnc v p) •
      f_to_vec (v "dim") (hLab v p.1 p.2.1 p.2.2 (accN v tanf p.2.1 p.2.2 (v "W3b"))) := by
  simp [vOutA, LinearMap.sum_apply]

/-- The HalfA row on its whole family at one amplitude table. -/
theorem rowA_family (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hr : ∀ g, SProp'.holds l3Defs (haFuel F v) (ampCtxA c g) draftHA.requires)
    (h : HLay v) (g : Nat → ℂ) :
    forgetRest (v "dim") (recs (v "cb") (v "W3b" * bandWidth v))
      (c_eval (HoareUnloop3HalfLowering.command v false aenv tb) (vInA v g * (vInA v g)ᴴ)) =
    forgetRest (v "dim") (recs (v "cb") (v "W3b" * bandWidth v))
      (vOutA v (arrAt aenv "Tanf") g * (vOutA v (arrAt aenv "Tanf") g)ᴴ) := by
  set cc := ampCtxA c g
  have hvc := ampCtxA_values c v hv g
  have htc : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ) := ht
  have hbc : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ) := hb
  have hBA := ha_blockAt F cc v aenv tb hvc htc hbc (hr g)
  have hin : Ket.toVec l3Defs (haFuel F v) cc (v "dim") haInKet = vInA v g := by
    rw [ha_in_vector _ cc v hvc h, vInA_apply]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampCtxA_amp]
  have hout : Ket.toVec l3Defs (haFuel F v) cc (v "dim") haOutKet =
      vOutA v (arrAt aenv "Tanf") g := by
    rw [ha_out_vector F cc v aenv hvc htc h, vOutA_apply]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampCtxA_amp]
  have hA : AssertionHolds l3Defs (haFuel F v) cc (v "dim") draftHA.assumes
      (vInA v g * (vInA v g)ᴴ) := by
    rw [ha_assumes]
    apply satisfiesKetStab_of_eq
    rw [hin]
  have hE := hBA _ hA
  rw [ha_ensures] at hE
  change forgetRest (v "dim") (restWires (v "dim") (Ket.wires l3Defs (haFuel F v) cc haOutKet))
      _ = forgetRest (v "dim") (restWires (v "dim") (Ket.wires l3Defs (haFuel F v) cc haOutKet))
        (Ket.toVec l3Defs (haFuel F v) cc (v "dim") haOutKet *
          (Ket.toVec l3Defs (haFuel F v) cc (v "dim") haOutKet)ᴴ) at hE
  rw [ha_out_rest _ cc v hvc h, hout] at hE
  exact hE

theorem hEnc_injective (v : String → Nat) (p q : Nat × Nat × Nat) (hp : p ∈ hIdx v)
    (hq : q ∈ hIdx v) (he : hEnc v p = hEnc v q) : p = q := by
  simp only [hIdx, Finset.mem_product, Finset.mem_range] at hp hq
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  unfold hEnc at he
  have e1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ v "dim") he
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] using! this
  rw [e1] at he
  have he2 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he)
  have e2 : p.2.1 = q.2.1 := by
    have := congrArg (· % 2 ^ v "w3") he2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] using! this
  rw [e2] at he2
  have e3 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he2)
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- The HalfA row on the pair of any two of its members. -/
theorem rowA_members (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hr : ∀ g, SProp'.holds l3Defs (haFuel F v) (ampCtxA c g) draftHA.requires)
    (h : HLay v) (p q : Nat × Nat × Nat) (hp : p ∈ hIdx v) (hq : q ∈ hIdx v) :
    forgetRest (v "dim") (recs (v "cb") (v "W3b" * bandWidth v))
      (c_eval (HoareUnloop3HalfLowering.command v false aenv tb)
        (outerOf (v "dim") (hLab v p.1 p.2.1 p.2.2 0) (hLab v q.1 q.2.1 q.2.2 0))) =
    forgetRest (v "dim") (recs (v "cb") (v "W3b" * bandWidth v))
      (outerOf (v "dim")
        (hLab v p.1 p.2.1 p.2.2 (accN v (arrAt aenv "Tanf") p.2.1 p.2.2 (v "W3b")))
        (hLab v q.1 q.2.1 q.2.2 (accN v (arrAt aenv "Tanf") q.2.1 q.2.2 (v "W3b")))) := by
  have hc := marginal_pair_of_pure_family (HoareUnloop3HalfLowering.command v false aenv tb)
    (recs (v "cb") (v "W3b" * bandWidth v)) (vInA v) (vOutA v (arrAt aenv "Tanf"))
    (fun g ↦ rowA_family F c v aenv tb hv ht hb hr h g)
    (Pi.single (hEnc v p) 1) (Pi.single (hEnc v q) 1)
  have single (w : Nat × Nat × Nat) (hw : w ∈ hIdx v) (G : Nat × Nat × Nat → Nat → Bool) :
      (∑ p' ∈ hIdx v, (Pi.single (hEnc v w) (1 : ℂ) : Nat → ℂ) (hEnc v p') •
        f_to_vec (v "dim") (G p')) = f_to_vec (v "dim") (G w) := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro q' hq' hne
      rw [Pi.single_apply, ite_eq_right (fun he ↦ hne (hEnc_injective v q' w hq' hw he)), zero_smul]
    · intro hn; exact absurd hw hn
  rw [vInA_apply, vInA_apply, vOutA_apply, vOutA_apply,
    single p hp (fun p' ↦ hLab v p'.1 p'.2.1 p'.2.2 0),
    single q hq (fun p' ↦ hLab v p'.1 p'.2.1 p'.2.2 0),
    single p hp (fun p' ↦ hLab v p'.1 p'.2.1 p'.2.2
      (accN v (arrAt aenv "Tanf") p'.2.1 p'.2.2 (v "W3b"))),
    single q hq (fun p' ↦ hLab v p'.1 p'.2.1 p'.2.2
      (accN v (arrAt aenv "Tanf") p'.2.1 p'.2.2 (v "W3b")))] at hc
  exact hc

#verify_clean rowA_family
#verify_clean hEnc_injective
#verify_clean rowA_members

/-! ### HalfB on its members -/

noncomputable def vInB (v : String → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
  ∑ p ∈ hbIdxS v, (LinearMap.proj (hbEnc v p)).smulRight
    (f_to_vec (v "dim") (hLabB v (v "ms") p.1 p.2.1 p.2.2.1 p.2.2.2))

noncomputable def vOutB (v : String → Nat) (tanf : Nat → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
  ∑ p ∈ hbIdxS v, (LinearMap.proj (hbEnc v p)).smulRight
    (phiK v tanf (v "ms") p.2.2.2 p.2.1 p.2.2.1 (v "W3b") •
      f_to_vec (v "dim") (hLabB v (v "ms") p.1 p.2.1 p.2.2.1
        (accNB v tanf p.2.2.2 p.2.1 p.2.2.1 (v "W3b"))))

theorem vInB_apply (v : String → Nat) (g : Nat → ℂ) :
    vInB v g = ∑ p ∈ hbIdxS v, g (hbEnc v p) •
      f_to_vec (v "dim") (hLabB v (v "ms") p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp [vInB, LinearMap.sum_apply]

theorem vOutB_apply (v : String → Nat) (tanf : Nat → Nat) (g : Nat → ℂ) :
    vOutB v tanf g = ∑ p ∈ hbIdxS v,
      (g (hbEnc v p) * phiK v tanf (v "ms") p.2.2.2 p.2.1 p.2.2.1 (v "W3b")) •
        f_to_vec (v "dim") (hLabB v (v "ms") p.1 p.2.1 p.2.2.1
          (accNB v tanf p.2.2.2 p.2.1 p.2.2.1 (v "W3b"))) := by
  simp [vOutB, LinearMap.sum_apply, smul_smul]

/-- The HalfB row on its whole family at one amplitude table. -/
theorem rowB_family (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hr : ∀ g, SProp'.holds l3Defs (roundFuel F v) (ampCtxA c g) draftHB.requires)
    (h : HLayB v) (hmod : 0 < v "modulus") (g : Nat → ℂ) :
    forgetRest (v "dim") (recs (v "cb") (v "W3b" * bandWidth v))
      (c_eval (HoareUnloop3HalfLowering.command v true aenv tb) (vInB v g * (vInB v g)ᴴ)) =
    forgetRest (v "dim") (recs (v "cb") (v "W3b" * bandWidth v))
      (vOutB v (arrAt aenv "Tanf") g * (vOutB v (arrAt aenv "Tanf") g)ᴴ) := by
  set cc := ampCtxA c g
  have hvc := ampCtxA_values c v hv g
  have htc : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ) := ht
  have hbc : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ) := hb
  have hBA := hb_blockAt F cc v aenv tb hvc htc hbc (hr g)
  have hin : Ket.toVec l3Defs (roundFuel F v) cc (v "dim") hbInKet = vInB v g := by
    rw [hb_in_vector _ cc v hvc h, vInB_apply]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampCtxA_amp]
  have hout : Ket.toVec l3Defs (roundFuel F v) cc (v "dim") hbOutKet =
      vOutB v (arrAt aenv "Tanf") g := by
    rw [hb_out_vector F cc v aenv hvc htc h, vOutB_apply]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampCtxA_amp]
  have hA : AssertionHolds l3Defs (roundFuel F v) cc (v "dim") draftHB.assumes
      (vInB v g * (vInB v g)ᴴ) := by
    rw [hb_assumes]
    apply satisfiesKetStab_of_eq
    rw [hin]
  have hE := hBA _ hA
  rw [hb_ensures] at hE
  change forgetRest (v "dim") (restWires (v "dim") (Ket.wires l3Defs (roundFuel F v) cc hbOutKet))
      _ = forgetRest (v "dim") (restWires (v "dim") (Ket.wires l3Defs (roundFuel F v) cc hbOutKet))
        (Ket.toVec l3Defs (roundFuel F v) cc (v "dim") hbOutKet *
          (Ket.toVec l3Defs (roundFuel F v) cc (v "dim") hbOutKet)ᴴ) at hE
  rw [hb_out_rest _ cc v hvc h hmod, hout] at hE
  exact hE

theorem hbEnc_injective (v : String → Nat) (p q : Nat × Nat × Nat × Nat) (hp : p ∈ hbIdxS v)
    (hq : q ∈ hbIdxS v) (he : hbEnc v p = hbEnc v q) : p = q := by
  simp only [hbIdxS, Finset.mem_product, Finset.mem_range] at hp hq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  unfold hbEnc at he
  have e1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ v "dim") he
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] using! this
  rw [e1] at he
  have he2 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he)
  have e2 : p.2.1 = q.2.1 := by
    have := congrArg (· % 2 ^ v "w3") he2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] using! this
  rw [e2] at he2
  have he3 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he2)
  have e3 : p.2.2.1 = q.2.2.1 := by
    have := congrArg (· % 2 ^ (v "W3b" * v "w3")) he3
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp3, Nat.mod_eq_of_lt hq3] using! this
  rw [e3] at he3
  have e4 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he3)
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

/-- The HalfB row on the pair of any two of its members, with their phase products. -/
theorem rowB_members (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hr : ∀ g, SProp'.holds l3Defs (roundFuel F v) (ampCtxA c g) draftHB.requires)
    (h : HLayB v) (hmod : 0 < v "modulus") (p q : Nat × Nat × Nat × Nat)
    (hp : p ∈ hbIdxS v) (hq : q ∈ hbIdxS v) :
    forgetRest (v "dim") (recs (v "cb") (v "W3b" * bandWidth v))
      (c_eval (HoareUnloop3HalfLowering.command v true aenv tb)
        (outerOf (v "dim") (hLabB v (v "ms") p.1 p.2.1 p.2.2.1 p.2.2.2)
          (hLabB v (v "ms") q.1 q.2.1 q.2.2.1 q.2.2.2))) =
    forgetRest (v "dim") (recs (v "cb") (v "W3b" * bandWidth v))
      ((phiK v (arrAt aenv "Tanf") (v "ms") p.2.2.2 p.2.1 p.2.2.1 (v "W3b") *
          star (phiK v (arrAt aenv "Tanf") (v "ms") q.2.2.2 q.2.1 q.2.2.1 (v "W3b"))) •
        outerOf (v "dim")
          (hLabB v (v "ms") p.1 p.2.1 p.2.2.1
            (accNB v (arrAt aenv "Tanf") p.2.2.2 p.2.1 p.2.2.1 (v "W3b")))
          (hLabB v (v "ms") q.1 q.2.1 q.2.2.1
            (accNB v (arrAt aenv "Tanf") q.2.2.2 q.2.1 q.2.2.1 (v "W3b")))) := by
  have hc := marginal_pair_of_pure_family (HoareUnloop3HalfLowering.command v true aenv tb)
    (recs (v "cb") (v "W3b" * bandWidth v)) (vInB v) (vOutB v (arrAt aenv "Tanf"))
    (fun g ↦ rowB_family F c v aenv tb hv ht hb hr h hmod g)
    (Pi.single (hbEnc v p) 1) (Pi.single (hbEnc v q) 1)
  have single (w : Nat × Nat × Nat × Nat) (hw : w ∈ hbIdxS v)
      (G : Nat × Nat × Nat × Nat → Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ) :
      (∑ p' ∈ hbIdxS v, (Pi.single (hbEnc v w) (1 : ℂ) : Nat → ℂ) (hbEnc v p') • G p') =
        G w := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro q' hq' hne
      rw [Pi.single_apply, ite_eq_right (fun he ↦ hne (hbEnc_injective v q' w hq' hw he)), zero_smul]
    · intro hn; exact absurd hw hn
  simp only [vInB, vOutB, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply] at hc
  rw [single p hp, single q hq, single p hp, single q hq] at hc
  unfold outerOf
  rw [hc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-! ### The vent on labels carrying its record word -/

open HoareVentFull (inK outK draft_assumes draft_ensures wires_rest)
open HoareVent (Values Geometry lab)

noncomputable def vInV (v : String → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
  ∑ z ∈ Finset.range (2 ^ v "dim"), (LinearMap.proj z).smulRight (f_to_vec (v "dim") (lab v z))

noncomputable def vOutV (v : String → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ :=
  ∑ z ∈ Finset.range (2 ^ v "dim"), (LinearMap.proj z).smulRight
    (((-1 : ℂ) ^ HoareVent.cnt v z (v "width")) • f_to_vec (v "dim") (lab v z))

/-- The vent row on its whole family at one amplitude table (it names every wire). -/
theorem rowV_family (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Geometry v) (g : Nat → ℂ) :
    c_eval (HoareVent.command v) (vInV v g * (vInV v g)ᴴ) = vOutV v g * (vOutV v g)ᴴ := by
  let cc : Ctx := { c with amps := ("α", g) :: c.amps }
  have hvc : Values cc v := hv
  have hBA := HoareVentFull.blockAt F cc v hvc h
  have hin := HoareVentFull.family_density F cc v hvc h false
  have hout := HoareVentFull.family_density F cc v hvc h true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hin hout
  have hvec1 : vInV v g = ∑ z ∈ Finset.range (2 ^ v "dim"),
      HoareVent.coef cc v false z • f_to_vec (v "dim") (lab v z) := by
    simp only [vInV, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, HoareVent.coef]
    refine Finset.sum_congr rfl (fun z _ ↦ ?_)
    simp [cc, Ctx.lookupAmp]
  have hvec2 : vOutV v g = ∑ z ∈ Finset.range (2 ^ v "dim"),
      HoareVent.coef cc v true z • f_to_vec (v "dim") (lab v z) := by
    simp only [vOutV, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, HoareVent.coef, smul_smul]
    refine Finset.sum_congr rfl (fun z _ ↦ ?_)
    simp [cc, Ctx.lookupAmp]
  have hv1 : vInV v g * (vInV v g)ᴴ =
      superOf (v "dim") (Finset.range (2 ^ v "dim")) (HoareVent.coef cc v false)
        (lab v) := by
    rw [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket, hvec1]
  have hv2 : vOutV v g * (vOutV v g)ᴴ =
      superOf (v "dim") (Finset.range (2 ^ v "dim")) (HoareVent.coef cc v true)
        (lab v) := by
    rw [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket, hvec2]
  have hA : AssertionHolds l3Defs (F + 2) cc (v "dim") draftVent.assumes
      (vInV v g * (vInV v g)ᴴ) := by
    rw [draft_assumes]
    apply satisfiesKetStab_of_eq
    rw [hv1, ← hin]
    rfl
  have hE := hBA _ hA
  rw [draft_ensures] at hE
  change forgetRest (v "dim") (restWires (v "dim") (Ket.wires l3Defs (F + 2) cc outK)) _ =
    forgetRest (v "dim") (restWires (v "dim") (Ket.wires l3Defs (F + 2) cc outK))
      (Ket.toVec l3Defs (F + 2) cc (v "dim") outK *
        (Ket.toVec l3Defs (F + 2) cc (v "dim") outK)ᴴ) at hE
  have hrest : restWires (v "dim") (Ket.wires l3Defs (F + 2) cc outK) = [] :=
    wires_rest (F + 2) cc v hvc
  rw [hrest, forgetRest_nil, forgetRest_nil] at hE
  rw [hE, hv2, ← hout]
  rfl

/-- The vent row on the pair of any two of its members: the two record-word signs. -/
theorem rowV_members (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Geometry v) (z z' : Nat) (hz : z < 2 ^ v "dim") (hz' : z' < 2 ^ v "dim") :
    c_eval (HoareVent.command v) (outerOf (v "dim") (lab v z) (lab v z')) =
      ((-1 : ℂ) ^ HoareVent.cnt v z (v "width") *
        star ((-1 : ℂ) ^ HoareVent.cnt v z' (v "width"))) •
        outerOf (v "dim") (lab v z) (lab v z') := by
  have hc := marginal_pair_of_pure_family (HoareVent.command v) [] (vInV v) (vOutV v)
    (fun g ↦ by rw [forgetRest_nil, forgetRest_nil]; exact rowV_family F c v hv h g)
    (Pi.single z 1) (Pi.single z' 1)
  rw [forgetRest_nil, forgetRest_nil] at hc
  have single (w : Nat) (hw : w < 2 ^ v "dim")
      (G : Nat → Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ) :
      (∑ y ∈ Finset.range (2 ^ v "dim"), (Pi.single w (1 : ℂ) : Nat → ℂ) y • G y) = G w := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro q _ hne
      rw [Pi.single_apply, ite_eq_right hne, zero_smul]
    · intro hn; exact absurd (Finset.mem_range.mpr hw) hn
  simp only [vInV, vOutV, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply] at hc
  rw [single z hz, single z' hz', single z hz, single z' hz'] at hc
  unfold outerOf
  rw [hc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

#verify_clean rowB_family
#verify_clean hbEnc_injective
#verify_clean rowB_members
#verify_clean rowV_family
#verify_clean rowV_members

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
