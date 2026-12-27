import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupWriters
import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupPPValue
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame

/-!
# Coherent lookup source row at spectator scope

This module states the coherent lookup source row at spectator scope: every wire is named on entry
(`input_names_all`) and every wire but the measured record band on exit (`post_rest_mem`), bound to the
actual parsed gadget body. The circuit action is the maintained lookup command `command`
(`lookupPPCom`), applied to the whole family; `owned` and `spectList` name the bands the row owns and the
spectator slices around the record band, and `family_mem` places the family's members.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLookupContract

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLookupWriters HoareLookupCoherent LookupPP
open ResourceProof (gDefs gGadgets)

noncomputable abbrev command (v : String → Nat) (tanf : Nat → Nat) : BaseCom (v "dim") :=
  lookupPPCom (v "dim") (v "a") (v "W") (v "addrBase") (v "ppBase") (v "posBase")
    (v "posStride") (v "tOff") (v "cb") tanf

def owned (v : String → Nat) (fresh : Bool) : List Nat :=
  (strideWires (v "addrBase") 1 (v "a") ++
    strideWires (v "posBase") (v "posStride") (v "W")) ++
    strideWires (v "ppBase") 1 (2 ^ v "a") ++
    (if fresh then strideWires (v "cb") 1 (records v) else [])

/-- the two spectator slices around the record band -/
def spectList (v : String → Nat) : List Nat :=
  strideWires 0 1 (v "cb") ++ strideWires (recEnd v) 1 (v "dim" - recEnd v)

def writer (fresh : Bool) : Writer := if fresh then lpInput else lpPost

theorem writer_wires (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (fresh : Bool) :
    Writer.wires gDefs F c (writer fresh) = spectList v ++ owned v fresh := by
  obtain ⟨hA, hP, hZ, hR, hLo, hHi⟩ := band_values F c v hv h
  cases fresh <;> simp only [writer, Bool.false_eq_true, ite_false, ite_true, lpInput,
    lpPre, lpPost, lpSpect, lpSpectLo, lpSpectHi, lpAddrW, lpPPW, Writer.wires, hA, hP, hZ, hR,
    hLo, hHi, owned, spectList, List.append_nil, List.append_assoc]

theorem family_mem (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (fresh : Bool) (q : Nat) :
    q ∈ Ket.wires gDefs F c (lpFamily (writer fresh)) ↔ q ∈ spectList v ++ owned v fresh := by
  simp only [lpFamily, Ket.wires, List.mem_flatMap]
  constructor
  · rintro ⟨z, _, a, _, y, _, hq⟩
    rwa [writer_wires F _ v (hv.with_sums z a y) h fresh] at hq
  · intro hq
    refine ⟨0, ?_, 0, ?_, 0, ?_, ?_⟩
    · have hb := valN_pow gDefs F c (.lit 2) (.var "dim") 2 (v "dim")
        (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv _ (by simp [names])))
      simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · have ha : (c.withVar "z" (0 : ℂ)).lookupVar "a" = (v "a" : ℂ) := by
        simpa [Ctx.withVar, Ctx.lookupVar] using! hv "a" (by simp [names])
      have hb := valN_pow gDefs F (c.withVar "z" 0) (.lit 2) (.var "a") 2 (v "a")
        (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ ha)
      simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · have hW : ((c.withVar "z" (0 : ℂ)).withVar "addr" (0 : ℂ)).lookupVar "W" =
          (v "W" : ℂ) := by
        simpa [Ctx.withVar, Ctx.lookupVar] using! hv "W" (by simp [names])
      have hb := valN_pow gDefs F ((c.withVar "z" 0).withVar "addr" 0) (.lit 2) (.var "W") 2
        (v "W") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hW)
      simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · rwa [writer_wires F _ v (hv.with_sums 0 0 0) h fresh]

theorem mem_spectList (v : String → Nat) (q : Nat) :
    q ∈ spectList v ↔ q < v "cb" ∨ (recEnd v ≤ q ∧ q < v "dim") := by
  simp only [spectList, List.mem_append, mem_stride1]
  constructor
  · rintro (h | h) <;> omega
  · rintro (h | h)
    · left; omega
    · right; omega

theorem mem_owned (v : String → Nat) (fresh : Bool) (q : Nat) :
    q ∈ owned v fresh ↔
      (∃ j < v "a", v "addrBase" + j = q) ∨
      (∃ j < v "W", v "posBase" + v "posStride" * j = q) ∨
      (∃ j < 2 ^ v "a", v "ppBase" + j = q) ∨
      (fresh = true ∧ ∃ j < records v, v "cb" + j = q) := by
  cases fresh <;>
    simp only [owned, Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.mem_append,
      strideWires, List.mem_map, List.mem_range, Nat.one_mul, false_and, or_false, true_and,
      or_assoc]

theorem owned_lt (v : String → Nat) (h : Layout v) (fresh : Bool) (q : Nat)
    (hq : q ∈ owned v fresh) : q < v "dim" := by
  have hpow := Nat.two_pow_pos (v "a")
  have hpc := h.product_records
  have har := h.address_product
  have hda := h.data_address
  have hrf := h.records_fit
  rw [mem_owned] at hq
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨_, j, hj, rfl⟩
  · omega
  · have := Nat.mul_lt_mul_of_pos_left hj h.stride_pos; omega
  · omega
  · omega

theorem owned_below (v : String → Nat) (h : Layout v) (q : Nat)
    (hq : q ∈ owned v false) : q < v "cb" := by
  have hpow := Nat.two_pow_pos (v "a")
  have hpc := h.product_records
  have har := h.address_product
  have hda := h.data_address
  rw [mem_owned] at hq
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨hf, _⟩
  · omega
  · have := Nat.mul_lt_mul_of_pos_left hj h.stride_pos; omega
  · omega
  · exact absurd hf Bool.false_ne_true

/-- on entry every wire is named -/
theorem input_names_all (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) :
    restWires (v "dim") (Ket.wires gDefs F c (lpFamily lpInput)) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  rw [List.mem_range] at hq
  simp only [decide_eq_true_eq, not_not]
  have hre : recEnd v = v "cb" + records v := rfl
  apply (family_mem F c v hv h true q).mpr
  rw [List.mem_append, mem_spectList, mem_owned]
  by_cases hrec : v "cb" ≤ q ∧ q < recEnd v
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, q - v "cb", by omega, by omega⟩)))
  · left; omega

/-- on exit the record band is exactly what is unnamed -/
theorem post_rest_mem (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (q : Nat) :
    q ∈ restWires (v "dim") (Ket.wires gDefs F c (lpFamily lpPost)) ↔
      v "cb" ≤ q ∧ q < recEnd v := by
  have hre : recEnd v = v "cb" + records v := rfl
  have hm := family_mem F c v hv h false q
  simp only [writer, Bool.false_eq_true, ite_false] at hm
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  rw [hm, List.mem_append, mem_spectList]
  constructor
  · rintro ⟨hq, hn⟩
    by_contra hc
    apply hn
    by_cases hlo : q < v "cb"
    · left; left; exact hlo
    · left; right; omega
  · rintro ⟨hlo, hhi⟩
    have hrf := h.records_fit
    refine ⟨by omega, ?_⟩
    rintro ((hq | hq) | hq)
    · omega
    · omega
    · have := owned_below v h q hq; omega



end FormalRV.Audit.Gidney2025.HoareLookupContract
