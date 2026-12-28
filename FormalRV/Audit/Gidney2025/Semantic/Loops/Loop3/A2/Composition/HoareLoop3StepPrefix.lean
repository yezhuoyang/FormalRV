import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Callees
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfLoadedCore
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSubActionConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictFamily

/-!
# Forward third-loop step, statements 1-5: copies, product, table and subtraction

This module covers statements 1-5 of the forward third-loop step `gLoop3Step`: the two address copies,
the power product, the inline ANF table and the modular subtraction, each copy, product and subtraction
through its parsed callee row. The input is the parsed coherent family. `prefix_family` takes it through
statements 1-4 to the label `loadL`, and `sub_marginal` through statement 5 to `subL`, the subtraction's
records forgotten, as its row states. `Geo` collects the step's layout facts and `recSub`, `recMx`,
`recRel`, `recBack` and `band` name its record bands.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3StepCells

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Lowering (backBase productC tableC subtractC)
open HoareLoop3CopyContract (copyC)
open HoareAddNoCarryLabels (addAct)
open HoareAddNoCarryCoherent (recs mem_recs)

/-! ### Geometry -/

/-- The arithmetic facts of the step's layout, stated for `omega`. -/
structure Geo (v : String → Nat) : Prop where
  ell2 : 2 ≤ v "ell"
  w_pos : 0 < v "w3"
  pow_gt : 2 * v "w3" < 2 ^ (2 * v "w3")
  help_addr : v "helpBase" + 3 * (v "ell" + 2) ≤ v "addrBase"
  addr_pp : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  pp_cb : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "cb"
  back_eq : backBase v = v "cb" + 2 ^ (2 * v "w3") - 2 * v "w3" + 2 * v "ell"
  slot : backBase v + v "ell" ≤ v "rslot"
  slot_dim : v "rslot" < v "dim"
  dlog_res : v "dlogBase" + 3 * ((v "j" + 1) * v "w3") ≤ v "resBase"
  res_help : v "resBase" + 3 * ((v "k" + 1) * v "w3") ≤ v "helpBase"

theorem geo (v : String → Nat) (h : StepLayout v) : Geo v := by
  have hs := h.arithmetic.scratch_before_slot
  rw [HoareLoop3A2Parameters.old_back_base] at hs
  exact ⟨h.arithmetic.pair.width, h.window_pos, Nat.lt_two_pow_self, h.helper_address,
    h.address_product, h.product_records, rfl, hs, h.arithmetic.slot_fit, h.dlog_residue,
    h.residue_helper⟩

/-! ### The record bands of the step -/

/-- The subtraction's records. -/
def recSub (v : String → Nat) : List Nat := recs (v "cb") (v "ell")
/-- The readout's records. -/
def recMx (v : String → Nat) : List Nat := recs (v "cb" + v "ell") (v "ell" + 1)
/-- The first record of the product release. -/
def relBase (v : String → Nat) : Nat := v "cb" + 2 * v "ell" + 1
/-- The product release's records, as its consumed row forgets them. -/
def recRel (v : String → Nat) : List Nat :=
  HoareProductReleaseConsume.records (HoareLoop3A2Channel.releaseValues v)
/-- The add-back's local records. -/
def recBack (v : String → Nat) : List Nat := recs (backBase v) (v "ell")
/-- The whole local record band of the step. -/
def band (v : String → Nat) : List Nat := recs (v "cb") (HoareLoop3State.recordCount v)

theorem mem_band (v : String → Nat) (q : Nat) :
    q ∈ band v ↔ v "cb" ≤ q ∧ q < v "cb" + HoareLoop3State.recordCount v := by
  unfold band
  rw [mem_recs]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro hq; exact ⟨q - v "cb", by omega, by omega⟩

theorem mem_recs_iff (b n q : Nat) : q ∈ recs b n ↔ b ≤ q ∧ q < b + n := by
  rw [mem_recs]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro hq; exact ⟨q - b, by omega, by omega⟩

theorem recordCount_eq (v : String → Nat) (g : Geo v) :
    v "cb" + HoareLoop3State.recordCount v = backBase v + v "ell" := by
  have := g.back_eq; have := g.pow_gt
  unfold HoareLoop3State.recordCount; omega

theorem release_cb (v : String → Nat) :
    HoareLoop3A2Channel.releaseValues v "cb" = relBase v := by
  show HoareLoop1Lowering.relBase (HoareLoop3A2Lowering.values v) 0 = relBase v
  rw [HoareLoop3A2Parameters.release_base]
  rfl

theorem release_end (v : String → Nat) (g : Geo v) :
    HoareProductReleaseConsume.endRecord (HoareLoop3A2Channel.releaseValues v) = backBase v := by
  unfold HoareProductReleaseConsume.endRecord
  rw [release_cb]
  show relBase v + (2 ^ (2 * v "w3") - 2 * v "w3" - 1) = backBase v
  have := g.back_eq; have := g.pow_gt
  unfold relBase; omega

theorem mem_recRel (v : String → Nat) (g : Geo v) (q : Nat) :
    q ∈ recRel v ↔ relBase v ≤ q ∧ q < backBase v := by
  have hfit : HoareProductReleaseConsume.endRecord (HoareLoop3A2Channel.releaseValues v) ≤
      HoareLoop3A2Channel.releaseValues v "dim" := by
    rw [release_end v g]
    show backBase v ≤ v "dim"
    have := g.slot; have := g.slot_dim; omega
  unfold recRel
  rw [HoareProductReleaseConsume.records_mem _ hfit, release_cb, release_end v g]

theorem band_dim (v : String → Nat) (g : Geo v) : ∀ q ∈ band v, q < v "dim" := by
  intro q hq
  have := (mem_band v q).mp hq
  have := recordCount_eq v g; have := g.slot; have := g.slot_dim
  omega

/-! ### The copies, product and table on the parsed family -/

/-- The label after the copies, the power product and the ANF table. -/
noncomputable def loadL (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) : Nat → Bool :=
  HoareAnfLookupPrefix.loaded (2 * v "w3") (v "ell" + 1) (v "helpBase") (v "addrBase")
    (v "ppBase") (v "tOff") (arrAt aenv "Tanf") (HoareLoop3CoherentCopies.copied v f)

/-- The label after the subtraction. -/
noncomputable def subL (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) : Nat → Bool :=
  addAct (v "helpBase") (v "ell" - 1) (loadL v aenv f)

theorem loadL_eq (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) :
    loadL v aenv f = HoareAnfMiddleConsume.load (HoareLoop3A2Lowering.values v) 0 aenv
      (HoareLoop3CoherentCopies.copied v f) := by
  simp [loadL, HoareAnfMiddleConsume.load, HoareLoop3A2Lowering.values,
    HoareLoop3A2VentLowering.values]

/-- Statements 1-4 through the parsed cascade and product rows and the inline table. -/
theorem prefix_family (R : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v) (aenv : ArrEnv)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ j < 2 ^ (2 * v "w3"), lab x (v "ppBase" + j) = false) :
    c_eval (tableC v aenv) (c_eval (productC v) (c_eval (copyC v false)
      (c_eval (copyC v true) (superOf (v "dim") S a lab)))) =
      superOf (v "dim") S a (fun x ↦ loadL v aenv (lab x)) := by
  have g := geo v h
  have hcp := HoareLoop3CoherentCopies.copies R c v
    (fun high ↦ HoareLoop3CopyContract.geometry v h high) S a lab
    (fun high ↦ HoareLoop3A2Callees.copies R c v high)
  replace hcp := (c_eval_useq _ _ _).symm.trans hcp
  change c_eval (copyC v false) (c_eval (copyC v true) (superOf (v "dim") S a lab)) = _ at hcp
  rw [hcp]
  have hcop : ∀ x ∈ S, ∀ j < 2 ^ (2 * v "w3"),
      HoareLoop3CoherentCopies.copied v (lab x) (v "ppBase" + j) = false := by
    intro x hx j hj
    rw [HoareLoop3CoherentCopies.copied_off v _ _ (Or.inr (by have := g.addr_pp; omega))]
    exact hpp x hx j hj
  have hch := HoareAnfLookupPrefix.channel_of_product_row R
    (HoareLoop3A2Callees.releaseContext c v) (HoareLoop3A2Channel.releaseValues v)
    (HoareLoop3A2Callees.release_values c v hv) (by
      change 0 < 2 * v "w3"; have := g.w_pos; omega)
    (by change v "addrBase" + 2 * v "w3" ≤ v "ppBase"; exact g.addr_pp)
    (by change v "ppBase" + 2 ^ (2 * v "w3") ≤ v "dim"
        have := g.pp_cb; have := g.back_eq; have := g.slot; have := g.slot_dim
        have := g.pow_gt; omega)
    (v "ell" + 1) (v "helpBase") (v "tOff")
    (by change v "helpBase" + 3 * (v "ell" + 1) ≤ v "ppBase"
        have := g.help_addr; have := g.addr_pp; omega)
    (arrAt aenv "Tanf") S a (fun x ↦ HoareLoop3CoherentCopies.copied v (lab x)) hcop
    (productC v) (HoareLoop3A2Callees.product R c v hv)
  replace hch := (c_eval_useq _ _ _).symm.trans hch
  exact hch

/-- Statement 5 through the parsed subtraction row: its records are forgotten. -/
theorem sub_marginal (F R : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v) (aenv : ArrEnv)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ j < 2 ^ (2 * v "w3"), lab x (v "ppBase" + j) = false)
    (hcarry : ∀ x ∈ S, ∀ k < v "ell" + 1, lab x (v "helpBase" + (3 * k + 2)) = false)
    (hrec : ∀ x ∈ S, ∀ k < v "ell", lab x (v "cb" + k) = false) :
    forgetRest (v "dim") (recSub v) (c_eval (subtractC v) (c_eval (tableC v aenv)
      (c_eval (productC v) (c_eval (copyC v false) (c_eval (copyC v true)
        (superOf (v "dim") S a lab)))))) =
      forgetRest (v "dim") (recSub v) (superOf (v "dim") S a (fun x ↦ subL v aenv (lab x))) := by
  have g := geo v h
  have hpg := g.pow_gt
  have hha := g.help_addr
  have hap := g.addr_pp
  have hpc := g.pp_cb
  rw [prefix_family R c v hv h aenv S a lab hpp]
  have hk : 0 < 2 * v "w3" := by have := g.w_pos; omega
  have hsep : v "helpBase" + 3 * (v "ell" + 1) ≤ v "ppBase" := by
    have := g.help_addr; have := g.addr_pp; omega
  have hframe (x : ι) (q : Nat) (hq : ∀ i < v "ell" + 1, q ≠ v "helpBase" + 3 * i)
      (hp : q < v "addrBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q) :
      loadL v aenv (lab x) q = lab x q := by
    unfold loadL
    rw [HoareAnfLookupPrefix.outside _ _ _ _ _ _ _ hk g.addr_pp hsep _ q hq (by
      rcases hp with hp | hp
      · left; have := g.addr_pp; omega
      · right; exact hp)]
    apply HoareLoop3CoherentCopies.copied_off
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (by have := g.addr_pp; omega)
  have hl : HoareModAddSubCoherent.LayoutAt (v "dim") (v "helpBase") (v "ell") (v "cb") := by
    have := g.ell2; have := g.help_addr; have := g.addr_pp; have := g.pp_cb
    have := g.back_eq; have := g.slot; have := g.slot_dim; have := g.pow_gt
    exact ⟨by omega, by omega, by omega⟩
  exact HoareModAddSubActionConsume.row_on_action F (HoareLoop3A2Callees.subContext c v)
    (v "dim") (v "helpBase") (v "ell") (v "cb") (HoareLoop3A2Callees.sub_values c v) hl
    S a (fun x ↦ loadL v aenv (lab x))
    (fun x hx k hk' ↦ by
      change loadL v aenv (lab x) (v "helpBase" + (3 * k + 2)) = false
      rw [hframe x _ (fun i _ ↦ by omega) (Or.inl (by omega))]
      exact hcarry x hx k hk')
    (fun x hx k hk' ↦ by
      change loadL v aenv (lab x) (v "cb" + k) = false
      rw [hframe x _ (fun i _ ↦ by omega) (Or.inr (by omega))]
      exact hrec x hx k hk')
    (recSub v) (fun q hlo hhi ↦ (mem_recs_iff _ _ _).mpr ⟨hlo, hhi⟩) (subtractC v)
    (HoareLoop3A2Callees.subtract F c v)

#verify_clean geo
#verify_clean mem_band
#verify_clean mem_recs_iff
#verify_clean recordCount_eq
#verify_clean release_cb
#verify_clean release_end
#verify_clean mem_recRel
#verify_clean band_dim
#verify_clean loadL_eq
#verify_clean prefix_family
#verify_clean sub_marginal

end FormalRV.Audit.Gidney2025.HoareLoop3StepCells
