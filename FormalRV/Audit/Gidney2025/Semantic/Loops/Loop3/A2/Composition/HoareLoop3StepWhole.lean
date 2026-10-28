import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3StepBack

/-!
# Whole forward third-loop step on a coherent family

This module proves `step_channel`: the whole forward third-loop step on a coherent input family, from its
callees' parsed rows. The output's saved record is classical, and each reading of it, with the local
record band forgotten, is half of the pure family carrying the saved-sign phase and the step's output
labels `outL`. The readout readings sum out, each carrying the uniform weight `(1/2)^(ell+1)`.
`StepIn` names the clean input cells the channel reads, and `mid_supported` shows that a positive state
whose subtraction marginal is an admitted family is supported on admitted labels.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3StepCells

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter (labelOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_off)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering (backBase copyC productC tableC subtractC readoutC ventC releaseC
  backC)
open HoareAddNoCarryCoherent (recs mem_recs)
open ReadoutGraphSupport (Meets Supported)
open GidneyEkera2021.SemanticProof (ppUpto)

/-! ### The input family's cells -/

/-- The clean cells of the parsed input family that the channel reads. -/
structure StepIn (v : String → Nat) (f : Nat → Bool) : Prop where
  pp : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false
  rail0 : ∀ k < v "ell" + 1, f (v "helpBase" + 3 * k) = false
  rail2 : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 2)) = false
  flag : f (v "helpBase" + ModAddBackRow.flagW (v "ell")) = false
  band : ∀ q, v "cb" ≤ q → q < v "cb" + HoareLoop3State.recordCount v → f q = false
  slot : f (v "rslot") = false

/-- The address after the two copies. -/
def cAddr (v : String → Nat) (f : Nat → Bool) : Nat :=
  addrW v (HoareLoop3CoherentCopies.copied v f)

section Labels
variable (v : String → Nat) (g : Geo v) (aenv : ArrEnv) (f : Nat → Bool) (hf : StepIn v f)
include g hf

omit g hf in
theorem cp_off (q : Nat) (hq : q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) :
    HoareLoop3CoherentCopies.copied v f q = f q :=
  HoareLoop3CoherentCopies.copied_off v f q hq

omit hf in
theorem cp_pp : 0 < 2 * v "w3" := by have := g.w_pos; omega

theorem cp_carry : ∀ i < v "ell" + 1,
    HoareLoop3CoherentCopies.copied v f (v "helpBase" + (3 * i + 2)) = false := by
  intro i hi
  have := g.help_addr
  rw [cp_off v f _ (Or.inl (by omega))]
  exact hf.rail2 i hi

theorem cp_zero_pp : ∀ i < 2 ^ (2 * v "w3"),
    HoareLoop3CoherentCopies.copied v f (v "ppBase" + i) = false := by
  intro i hi
  have := g.addr_pp
  rw [cp_off v f _ (Or.inr (by omega))]
  exact hf.pp i hi

theorem cp_zero_rail0 : ∀ i < v "ell" + 1,
    HoareLoop3CoherentCopies.copied v f (v "helpBase" + 3 * i) = false := by
  intro i hi
  have := g.help_addr
  rw [cp_off v f _ (Or.inl (by omega))]
  exact hf.rail0 i hi

omit g hf in
theorem cp_addr : ∀ i < 2 * v "w3",
    HoareLoop3CoherentCopies.copied v f (v "addrBase" + i) = (cAddr v f).testBit i := by
  intro i hi
  exact (testBit_bitWord (fun t ↦ HoareLoop3CoherentCopies.copied v f (v "addrBase" + t))
    _ i hi).symm

theorem cp_band (q : Nat) (hlo : v "cb" ≤ q)
    (hhi : q < v "cb" + HoareLoop3State.recordCount v) :
    HoareLoop3CoherentCopies.copied v f q = false := by
  have := g.addr_pp; have := g.pp_cb; have := g.pow_gt
  rw [cp_off v f _ (Or.inr (by omega))]
  exact hf.band q hlo hhi

theorem subL_frame (q : Nat) (hq : v "helpBase" + 3 * (v "ell" + 1) ≤ q)
    (hqp : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q) :
    subL v aenv f q = HoareLoop3CoherentCopies.copied v f q :=
  HoareAnfLoadedCore.add_frame (2 * v "w3") (v "ell") (v "helpBase") (v "addrBase")
    (v "ppBase") (v "tOff") (arrAt aenv "Tanf") (HoareLoop3CoherentCopies.copied v f)
    (cp_pp v g) (by have := g.ell2; omega) (g.help_addr) (g.addr_pp) (cp_carry v g f hf) q hq hqp

theorem subL_addr : addrW v (subL v aenv f) = cAddr v f := by
  apply (bitWord_eq_iff _ _ _ (bitWord_lt _ _)).mpr
  intro i hi
  exact HoareAnfLoadedCore.add_address (2 * v "w3") (v "ell") (v "helpBase") (v "addrBase")
    (v "ppBase") (v "tOff") (arrAt aenv "Tanf") (HoareLoop3CoherentCopies.copied v f)
    (cp_pp v g) (by have := g.ell2; omega) (g.help_addr) (g.addr_pp) (cp_carry v g f hf)
    (cAddr v f) (cp_addr v f) i hi

/-- The subtraction's output label is admitted to the readout, vent and release. -/
theorem subL_mid : MidAdm v aenv (subL v aenv f) := by
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.back_eq
  have := g.pow_gt; have := g.ell2
  have hrc := recordCount_eq v g
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun j hj ↦ ?_, fun q hlo hhi ↦ ?_⟩
  · rw [subL_frame v g aenv f hf _ (by unfold mxRec; omega) (Or.inr (by unfold mxRec; omega))]
    exact cp_band v g f hf _ (by unfold mxRec; omega) (by unfold mxRec; omega)
  · rw [subL_addr v g aenv f hf]
    exact HoareAnfLoadedCore.add_word (2 * v "w3") (v "ell") (v "helpBase") (v "addrBase")
      (v "ppBase") (v "tOff") (arrAt aenv "Tanf") (HoareLoop3CoherentCopies.copied v f)
      (cp_pp v g) (by omega) (g.help_addr) (g.addr_pp) (cp_carry v g f hf) (cAddr v f)
      (cp_zero_pp v g f hf) (cp_addr v f) (cp_zero_rail0 v g f hf) k hk
  · rw [subL_addr v g aenv f hf]
    exact HoareAnfLoadedCore.add_tree (2 * v "w3") (v "ell") (v "helpBase") (v "addrBase")
      (v "ppBase") (v "tOff") (arrAt aenv "Tanf") (HoareLoop3CoherentCopies.copied v f)
      (cp_pp v g) (by omega) (g.help_addr) (g.addr_pp) (cp_carry v g f hf) (cAddr v f)
      (cp_zero_pp v g f hf) (cp_addr v f) j hj
  · unfold relBase at hlo
    rw [subL_frame v g aenv f hf _ (by omega) (Or.inr (by omega))]
    exact cp_band v g f hf q (by omega) (by omega)

/-- The add-back input facts of the output of the lookup, subtraction, readout and release. -/
theorem core_facts (b : Nat)
    (hb : ∀ k < v "ell" + 1, f (v "helpBase" + (3 * k + 1)) = b.testBit k) :
    HoareModAddBackLabels.InputFacts (v "helpBase") (v "ell") (backBase v)
      (v "rslot" - backBase v) ((table v aenv (cAddr v f) + b) % 2 ^ (v "ell" + 1))
      (coreL v (subL v aenv f)) := by
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.back_eq
  have := g.pow_gt; have := g.ell2; have := g.slot
  have hrc := recordCount_eq v g
  exact HoareAnfLoadedCore.core_input (2 * v "w3") (v "ell") (v "helpBase") (v "addrBase")
    (v "ppBase") (v "tOff") (arrAt aenv "Tanf") (HoareLoop3CoherentCopies.copied v f)
    (cp_pp v g) (by omega) (g.help_addr) (g.addr_pp) (cp_carry v g f hf) (mxRec v) (backBase v)
    (v "rslot" - backBase v) (cAddr v f) b (by unfold mxRec; omega) (by unfold mxRec; omega)
    (cp_zero_pp v g f hf) (cp_addr v f) (cp_zero_rail0 v g f hf)
    (by rw [cp_off v f _ (Or.inl (by unfold ModAddBackRow.flagW; omega))]; exact hf.flag)
    (fun k hk ↦ by rw [cp_off v f _ (Or.inl (by omega))]; exact hb k hk)
    (fun k hk ↦ cp_band v g f hf _ (by unfold mxRec; omega) (by unfold mxRec; omega))
    (fun k hk ↦ cp_band v g f hf _ (by omega) (by omega))
    (by rw [show backBase v + (v "rslot" - backBase v) = v "rslot" by omega,
      cp_off v f _ (Or.inr (by omega))]; exact hf.slot)

theorem core_meets : Meets (backCells v) (coreL v (subL v aenv f)) := by
  have hi := core_facts v g aenv f hf (rail1W v f)
    (fun k hk ↦ (testBit_bitWord (fun k ↦ f (v "helpBase" + (3 * k + 1))) _ k hk).symm)
  intro p hp
  have hm := backCells_mem v p hp
  have := g.slot
  rw [hm.1]
  rcases hm.2 with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | h | h
  · rw [h]; exact hi.flag
  · rw [h]; exact hi.rail0 k hk
  · rw [h]; exact hi.rail2 k hk
  · obtain ⟨k, hk, he⟩ : ∃ k < v "ell", p.1 = backBase v + k := ⟨p.1 - backBase v, by omega,
      by omega⟩
    rw [he]; exact hi.scratch k hk
  · rw [h]
    have e := hi.persistent
    rwa [show backBase v + (v "rslot" - backBase v) = v "rslot" by omega] at e

theorem core_rail1 :
    rail1W v (coreL v (subL v aenv f)) =
      (table v aenv (cAddr v f) + rail1W v f) % 2 ^ (v "ell" + 1) := by
  have hi := core_facts v g aenv f hf (rail1W v f)
    (fun k hk ↦ (testBit_bitWord (fun k ↦ f (v "helpBase" + (3 * k + 1))) _ k hk).symm)
  apply (bitWord_eq_iff _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
  intro k hk
  exact hi.rail1 k hk

end Labels

/-! ### Supported admission from the subtraction's marginal -/

/-- The admission cells of the readout, vent and release at one address. -/
noncomputable def midCells (v : String → Nat) (aenv : ArrEnv) (m : Nat) : List (Nat × Bool) :=
  (zeroBandCells (mxRec v) (v "ell" + 1) ++
    (List.range (v "ell" + 1)).map (fun k ↦ (v "helpBase" + 3 * k, (table v aenv m).testBit k))) ++
  ((List.range (2 ^ (2 * v "w3"))).map (fun j ↦ (v "ppBase" + j, ppUpto m j (2 * v "w3"))) ++
    zeroBandCells (relBase v) (backBase v - relBase v))

theorem midCells_mem (v : String → Nat) (aenv : ArrEnv) (m : Nat) (p : Nat × Bool)
    (hp : p ∈ midCells v aenv m) :
    (∃ k < v "ell" + 1, p = (mxRec v + k, false)) ∨
    (∃ k < v "ell" + 1, p = (v "helpBase" + 3 * k, (table v aenv m).testBit k)) ∨
    (∃ j < 2 ^ (2 * v "w3"), p = (v "ppBase" + j, ppUpto m j (2 * v "w3"))) ∨
    (∃ k < backBase v - relBase v, p = (relBase v + k, false)) := by
  simp only [midCells, List.mem_append, mem_zeroBandCells, List.mem_map, List.mem_range] at hp
  rcases hp with (h | ⟨k, hk, rfl⟩) | (⟨j, hj, rfl⟩ | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr h))

theorem midCells_fit (v : String → Nat) (g : Geo v) (aenv : ArrEnv) (m : Nat) :
    ∀ p ∈ midCells v aenv m, p.1 < v "dim" := by
  intro p hp
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.back_eq
  have := g.pow_gt; have := g.slot; have := g.slot_dim
  have e1 : mxRec v = v "cb" + v "ell" := rfl
  have e2 : relBase v = v "cb" + 2 * v "ell" + 1 := rfl
  rcases midCells_mem v aenv m p hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ |
    ⟨k, hk, rfl⟩ <;> dsimp only <;> omega

theorem midCells_off (v : String → Nat) (g : Geo v) (aenv : ArrEnv) (m : Nat) :
    ∀ p ∈ midCells v aenv m, ∀ q ∈ recSub v, p.1 ≠ q := by
  intro p hp q hq
  have hb := (mem_recs_iff _ _ _).mp hq
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.back_eq
  have := g.pow_gt
  have e1 : mxRec v = v "cb" + v "ell" := rfl
  have e2 : relBase v = v "cb" + 2 * v "ell" + 1 := rfl
  rcases midCells_mem v aenv m p hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ |
    ⟨k, hk, rfl⟩ <;> dsimp only <;> omega

theorem midAdm_meets (v : String → Nat) (g : Geo v) (aenv : ArrEnv) (f : Nat → Bool)
    (hf : MidAdm v aenv f) : ∀ p ∈ midCells v aenv (addrW v f), f p.1 = p.2 := by
  intro p hp
  rcases midCells_mem v aenv _ p hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ |
    ⟨k, hk, rfl⟩
  · exact hf.mx k hk
  · exact hf.word k hk
  · exact hf.tree k hk
  · have := g.back_eq; have := g.pow_gt
    exact hf.rel _ (by omega) (by omega)

theorem midAdm_of_meets (v : String → Nat) (g : Geo v) (aenv : ArrEnv) (f : Nat → Bool)
    (hf : ∀ p ∈ midCells v aenv (addrW v f), f p.1 = p.2) : MidAdm v aenv f := by
  have := g.back_eq; have := g.pow_gt
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun j hj ↦ ?_, fun q hlo hhi ↦ ?_⟩
  · exact hf _ (List.mem_append_left _ (List.mem_append_left _
      ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)))
  · exact hf _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))
  · exact hf _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
  · have e := hf (q, false) (List.mem_append_right _ (List.mem_append_right _
      ((mem_zeroBandCells _ _ _).mpr ⟨q - relBase v, by omega, by
        rw [show relBase v + (q - relBase v) = q by omega]⟩)))
    exact e

/-- A positive state whose subtraction marginal is an admitted family is supported on
admitted labels. -/
theorem mid_supported (v : String → Nat) (g : Geo v) (aenv : ArrEnv)
    (rho : DensityMat (v "dim")) (hpos : rho.PosSemidef)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (he : forgetRest (v "dim") (recSub v) rho =
      forgetRest (v "dim") (recSub v) (superOf (v "dim") S a lab))
    (hlab : ∀ x ∈ S, MidAdm v aenv (lab x)) : Supported (MidAdm v aenv) rho := by
  have := g.addr_pp; have := g.pp_cb; have := g.back_eq; have := g.pow_gt
  have := g.slot; have := g.slot_dim
  intro i j hij
  have hc := ReadoutGraphSupport.correlation_of_marginal (v "dim") (v "addrBase")
    (2 * v "w3") (by omega) (recSub v)
    (fun q hq ↦ by have := (mem_recs_iff _ _ _).mp hq; omega)
    (fun q hq w hw ↦ by
      have := (mem_recs_iff _ _ _).mp hq
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
      have := List.mem_range.mp hk
      omega)
    rho (superOf (v "dim") S a lab) hpos he (fun m ↦ midCells v aenv m.val)
    (fun m ↦ midCells_fit v g aenv m.val) (fun m ↦ midCells_off v g aenv m.val)
    (fun m ↦ ReadoutGraphSupport.branch_family_cells _ (v "addrBase") (2 * v "w3") (by omega)
      S a lab m _ (midCells_fit v g aenv m.val) (fun x hx hw p hp ↦ by
        have hm := midAdm_meets v g aenv (lab x) (hlab x hx)
        rw [show addrW v (lab x) = m.val from hw] at hm
        exact hm p hp)) i j hij
  exact ⟨midAdm_of_meets v g aenv _ hc.1, midAdm_of_meets v g aenv _ hc.2⟩

/-! ### The whole step -/

theorem superOf_pairs {ι : Type} (dim : Nat) (S : Finset ι) (a : ι → ℂ)
    (F : ι → Nat → Bool) :
    superOf dim S a F = ∑ p ∈ S ×ˢ S, (a p.1 * star (a p.2)) • outerOf dim (F p.1) (F p.2) := by
  unfold superOf
  rw [Finset.sum_product]

theorem branch_psd {dim : Nat} (base width : Nat) (m : Fin (2 ^ width)) (rho : DensityMat dim)
    (h : rho.PosSemidef) : (RecordPartition.branch dim base width m rho).PosSemidef := by
  have e := h.mul_mul_conjTranspose_same (RecordPartition.projector dim base width m)
  exact e

/-- The step's final label at one saved reading. -/
noncomputable def outL (v : String → Nat) (aenv : ArrEnv) (m : Nat) (f : Nat → Bool) :
    Nat → Bool :=
  HoareLoop3CoherentCopies.uncopied v (backL v m (coreL v (subL v aenv f)))

/-- The step's saved-sign phase at one saved reading. -/
noncomputable def outPhase (v : String → Nat) (aenv : ArrEnv) (m : Nat) (f : Nat → Bool) : ℂ :=
  backPhase v m (coreL v (subL v aenv f))

/-- The whole lowered forward step on a coherent input family, through its callees' parsed
rows: the saved record is classical, and each reading of it, with the local record band
forgotten, is half of the pure family with the saved-sign phase and the output labels. -/
theorem step_channel (F R B : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v) (aenv : ArrEnv)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab0 : ι → Nat → Bool)
    (hin : ∀ x ∈ S, StepIn v (lab0 x)) :
    RecordPartition.ClassicalOn (v "dim") (v "rslot") 1
        (c_eval (HoareLoop3A2Lowering.command v aenv) (superOf (v "dim") S a lab0)) ∧
      ∀ m : Fin (2 ^ 1), forgetRest (v "dim") (band v)
          (RecordPartition.branch (v "dim") (v "rslot") 1 m
            (c_eval (HoareLoop3A2Lowering.command v aenv) (superOf (v "dim") S a lab0))) =
        forgetRest (v "dim") (band v) ((1 / 2 : ℂ) • superOf (v "dim") S
          (fun x ↦ a x * outPhase v aenv m.val (lab0 x))
          (fun x ↦ outL v aenv m.val (lab0 x))) := by
  have g := geo v h
  have := g.help_addr; have := g.addr_pp; have := g.pp_cb; have := g.back_eq
  have := g.pow_gt; have := g.slot; have := g.slot_dim
  set ρ0 := superOf (v "dim") S a lab0 with hρ0
  have hpos0 : ρ0.PosSemidef := by
    rw [hρ0, superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hcmd : c_eval (HoareLoop3A2Lowering.command v aenv) ρ0 =
      c_eval (uncopyC v) (c_eval (backC v) (c_eval (releaseC v) (c_eval (ventC v aenv)
        (c_eval (readoutC v) (c_eval (subtractC v) (c_eval (tableC v aenv)
          (c_eval (productC v) (c_eval (copyC v false) (c_eval (copyC v true) ρ0))))))))) := by
    simp only [HoareLoop3A2Lowering.command, uncopyC, c_eval_useq]
  set ρ4 := c_eval (subtractC v) (c_eval (tableC v aenv) (c_eval (productC v)
    (c_eval (copyC v false) (c_eval (copyC v true) ρ0)))) with hρ4
  have hpos4 : ρ4.PosSemidef := c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _
    (c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _ hpos0))))
  have he4 := sub_marginal F R c v hv h aenv S a lab0 (fun x hx ↦ (hin x hx).pp)
    (fun x hx ↦ (hin x hx).rail2)
    (fun x hx k hk ↦ (hin x hx).band _ (by omega) (by
      have := recordCount_eq v g; omega))
  rw [← hρ4] at he4
  have hmid : ∀ x ∈ S, MidAdm v aenv (subL v aenv (lab0 x)) :=
    fun x hx ↦ subL_mid v g aenv (lab0 x) (hin x hx)
  have hsup4 := mid_supported v g aenv ρ4 hpos4 S a (fun x ↦ subL v aenv (lab0 x)) he4 hmid
  -- the pair form of the subtraction's marginal
  let T := S ×ˢ S
  let w : ι × ι → ℂ := fun p ↦ a p.1 * star (a p.2)
  have he4' : forgetRest (v "dim") (recSub v) ρ4 = forgetRest (v "dim") (recSub v)
      (∑ p ∈ T, w p • outerOf (v "dim") (subL v aenv (lab0 p.1)) (subL v aenv (lab0 p.2))) := by
    rw [he4, superOf_pairs]
  have hmeet4 : ∀ p ∈ T, w p ≠ 0 → MidAdm v aenv (subL v aenv (lab0 p.1)) ∧
      MidAdm v aenv (subL v aenv (lab0 p.2)) := fun p hp _ ↦
    ⟨hmid p.1 (Finset.mem_product.mp hp).1, hmid p.2 (Finset.mem_product.mp hp).2⟩
  -- one readout reading through the vent and release
  let τ : Fin (2 ^ (v "ell" + 1)) → DensityMat (v "dim") := fun mr ↦
    c_eval (releaseC v) (c_eval (ventC v aenv)
      (RecordPartition.branch (v "dim") (mxRec v) (v "ell" + 1) mr (c_eval (readoutC v) ρ4)))
  have hτ (mr : Fin (2 ^ (v "ell" + 1))) := mid_stage F R c v hv g aenv mr ρ4 hsup4 T w
    (fun p ↦ subL v aenv (lab0 p.1)) (fun p ↦ subL v aenv (lab0 p.2)) hmeet4 he4'
  have hτpos (mr : Fin (2 ^ (v "ell" + 1))) : (τ mr).PosSemidef :=
    c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _
      (branch_psd _ _ mr _ (c_eval_psd_preserving _ _ hpos4)))
  have hmeetB : ∀ p ∈ T, w p * (1 / 2 : ℂ) ^ (v "ell" + 1) ≠ 0 →
      Meets (backCells v) (coreL v (subL v aenv (lab0 p.1))) ∧
      Meets (backCells v) (coreL v (subL v aenv (lab0 p.2))) := fun p hp _ ↦
    ⟨core_meets v g aenv _ (hin p.1 (Finset.mem_product.mp hp).1),
      core_meets v g aenv _ (hin p.2 (Finset.mem_product.mp hp).2)⟩
  -- the readout's records are classical
  have hmx := mx_classical F c v g aenv ρ4 hsup4
  have hsum : c_eval (releaseC v) (c_eval (ventC v aenv) (c_eval (readoutC v) ρ4)) =
      ∑ mr, τ mr := by
    rw [hmx, c_eval_finset_sum, c_eval_finset_sum]
  -- the add-back's input is supported on its admission
  have hsat : satCells (v "dim") (backCells v) (∑ mr, τ mr) := by
    apply satCells_sum
    intro mr _
    exact ReadoutGraphSupport.satCells_of_marginal (midRecs v) (midRecs_dim v g) (backCells v)
      (backCells_fit v g) (backCells_off v g) (τ mr) (hτpos mr) T _ _ _ (hτ mr) hmeetB
  have hsupB := ReadoutGraphSupport.supported_of_satCells (backCells v) (backCells_fit v g) _ hsat
  -- the saved record is classical after the add-back
  have hclassB : c_eval (backC v) (∑ mr, τ mr) = ∑ m : Fin (2 ^ 1),
      RecordPartition.branch (v "dim") (v "rslot") 1 m (c_eval (backC v) (∑ mr, τ mr)) := by
    let D : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
      ReadoutGraphSupport.evalLin (backC v) -
        ∑ m, HoareUnloop3StepCells.selectLin (backC v) (v "rslot") 1 m
    have hD (x : DensityMat (v "dim")) : D x = c_eval (backC v) x -
        ∑ m, RecordPartition.branch (v "dim") (v "rslot") 1 m (c_eval (backC v) x) := by
      show ReadoutGraphSupport.evalLin (backC v) x -
        (∑ m, HoareUnloop3StepCells.selectLin (backC v) (v "rslot") 1 m) x = _
      rw [LinearMap.coe_sum, Finset.sum_apply]
      rfl
    have hz := linear_zero_of_supported (Meets (backCells v)) D (fun f f' hf hf' ↦ by
      rw [hD, sub_eq_zero]
      exact (back_pair B c v hv h 0 (recBack v)
        (fun q hlo hhi ↦ (mem_recs_iff _ _ _).mpr ⟨hlo, hhi⟩) f f' hf hf').1) _ hsupB
    rw [hD] at hz
    exact sub_eq_zero.mp hz
  have lin {τ' : Type} (K : List Nat) (U : Finset τ') (X : τ' → DensityMat (v "dim")) :
      forgetRest (v "dim") K (∑ t ∈ U, X t) = ∑ t ∈ U, forgetRest (v "dim") K (X t) :=
    c_eval_finset_sum _ _ _
  refine ⟨?_, fun m ↦ ?_⟩
  · rw [hcmd, hsum]
    unfold RecordPartition.ClassicalOn
    conv_lhs => rw [hclassB]
    rw [c_eval_finset_sum]
    exact Finset.sum_congr rfl (fun m _ ↦ (uncopy_branch R c v h m _).symm)
  · rw [hcmd, hsum, uncopy_branch R c v h m]
    have hlin : RecordPartition.branch (v "dim") (v "rslot") 1 m
        (c_eval (backC v) (∑ mr, τ mr)) =
        ∑ mr, RecordPartition.branch (v "dim") (v "rslot") 1 m (c_eval (backC v) (τ mr)) := by
      rw [c_eval_finset_sum]
      exact map_sum (branchLin (v "dim") (v "rslot") 1 m) _ _
    rw [hlin, c_eval_finset_sum, lin]
    have hsubBand : ∀ q ∈ recBack v ++ midRecs v, q ∈ band v := by
      intro q hq
      apply (mem_band v q).mpr
      have hrc := recordCount_eq v g
      rcases List.mem_append.mp hq with hq | hq
      · have := (mem_recs_iff _ _ _).mp hq; omega
      · have := (mem_midRecs v g q).mp hq; omega
    have hKdim : ∀ q ∈ recBack v ++ midRecs v, v "cb" ≤ q ∧ q < v "dim" := by
      intro q hq
      have := (mem_band v q).mp (hsubBand q hq)
      have := band_dim v g q (hsubBand q hq)
      omega
    let P : DensityMat (v "dim") := ∑ p ∈ T,
      ((w p * (1 / 2 : ℂ) ^ (v "ell" + 1)) *
        (outPhase v aenv m.val (lab0 p.1) * star (outPhase v aenv m.val (lab0 p.2)) *
          (1 / 2 : ℂ))) • outerOf (v "dim") (outL v aenv m.val (lab0 p.1))
            (outL v aenv m.val (lab0 p.2))
    have hterm (mr : Fin (2 ^ (v "ell" + 1))) :
        forgetRest (v "dim") (band v) (c_eval (uncopyC v)
          (RecordPartition.branch (v "dim") (v "rslot") 1 m (c_eval (backC v) (τ mr)))) =
        forgetRest (v "dim") (band v) P := by
      have hb := back_stage B c v hv h m (τ mr) (hτpos mr) T
        (fun p ↦ w p * (1 / 2 : ℂ) ^ (v "ell" + 1))
        (fun p ↦ coreL v (subL v aenv (lab0 p.1))) (fun p ↦ coreL v (subL v aenv (lab0 p.2)))
        hmeetB (hτ mr)
      have hu := uncopy_stage R c v h (recBack v ++ midRecs v) hKdim _ T _ _ _ hb
      rw [← forgetRest_absorb_subset (v "dim") (recBack v ++ midRecs v) (band v) hsubBand
        (fun q hq ↦ (hKdim q hq).2), hu,
        forgetRest_absorb_subset (v "dim") (recBack v ++ midRecs v) (band v) hsubBand
          (fun q hq ↦ (hKdim q hq).2)]
      rfl
    rw [Finset.sum_congr rfl (fun mr _ ↦ hterm mr), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      ← FormalRV.QParamSpec.BasisForget.forgetRest_smul]
    congr 1
    rw [superOf_pairs, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [smul_smul, smul_smul]
    congr 1
    have h2 : ((2 ^ (v "ell" + 1) : Nat) : ℂ) * (1 / 2 : ℂ) ^ (v "ell" + 1) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      norm_num
    simp only [w]
    rw [star_mul']
    linear_combination ((a p.1 * star (a p.2)) *
      (outPhase v aenv m.val (lab0 p.1) * star (outPhase v aenv m.val (lab0 p.2)) *
        (1 / 2 : ℂ))) * h2

#verify_clean cp_carry
#verify_clean subL_frame
#verify_clean subL_addr
#verify_clean subL_mid
#verify_clean core_facts
#verify_clean core_meets
#verify_clean core_rail1
#verify_clean midAdm_meets
#verify_clean midAdm_of_meets
#verify_clean mid_supported
#verify_clean superOf_pairs
#verify_clean branch_psd
#verify_clean step_channel

end FormalRV.Audit.Gidney2025.HoareLoop3StepCells
