import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqNum
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRel

/-!
# The third loop's call on the `abOnePrime` unit

This module describes the third loop's call on the unit from the unit's own `requires`, read as
`ABNum`: its layout (`w3_layout`), the positions of its given records (`w3_given`), and its geometry on
the unit (`w3_geo`), which relates it to the unit's master label. It follows Gidney2025's `OnePrimeRel`.

The call is `gOnePrime`'s: the same arguments on the same record bands, so the call values are
Gidney2025's `w3v` and the conclusions are stated on Gidney2025's `HoareLoop3Layout.Layout` and `L3Geo`.
Neither of the two bounds that `ABNum` weakens enters: the layout reads `W3a*w3 ≤ D`, not the bound
against `cl`, and nothing here reads the fourth loop's window. `w3_localEnd` holds of the call values
alone.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open HoareLoop3Coherent (givenW savedN spanN endN mzB recPosV nRec tripsW)

/-- the gadget's parameter values at its call, as a simp set -/
local macro "w3simp" : tactic => `(tactic| simp only [w3v_dim, w3v_D, w3v_cl, w3v_W3a,
  w3v_W3b, w3v_w3, w3v_ell, w3v_dlogBase, w3v_resBase, w3v_helpBase, w3v_addrBase, w3v_ppBase,
  w3v_top, w3v_recTop, w3v_i, w3v_P, w3v_m, w3v_expBase, w3v_accBase, w3v_f, w3v_cb, w3v_recBase])
local macro "w3simp" " at " h:ident : tactic => `(tactic| simp only [w3v_dim, w3v_D, w3v_cl,
  w3v_W3a, w3v_W3b, w3v_w3, w3v_ell, w3v_dlogBase, w3v_resBase, w3v_helpBase, w3v_addrBase,
  w3v_ppBase, w3v_top, w3v_recTop, w3v_i, w3v_P, w3v_m, w3v_expBase, w3v_accBase, w3v_f, w3v_cb,
  w3v_recBase] at $h:ident)

/-- the third loop's record span ends at the fourth loop's record base -/
theorem w3_localEnd (TB : Tables) (v : String → Nat) :
    HoareLoop3Layout.localEnd (w3v TB v) = cb4 v := by
  unfold HoareLoop3Layout.localEnd HoareLoop3Layout.firstSize HoareLoop3Layout.roundSize
    HoareLoop3Layout.stepSize HoareLoop3State.recordCount cb4 HoareLoop3Coherent.spanN
  w3simp
  omega

/-- the third loop's layout, from the unit's `requires` -/
theorem w3_layout (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i")) :
    HoareLoop3Layout.Layout (w3v TB v) := by
  have g := N.geo
  have := g.exp_dlog; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.addr_top; have := g.top_dim; have := g.top_cb
  have := g.recs_fit; have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hr := rb_ge' v g
  have hc : cb4 v ≤ v "cb" + pW v := by unfold cb4 cb3 cb2 pW; omega
  have : v "cb" ≤ cb3 v := by unfold cb3 cb2; omega
  have hW3b : 0 < v "W3b" := by
    rcases Nat.eq_zero_or_pos (v "W3b") with h0 | h0
    · have := N.ellW3; rw [h0, Nat.zero_mul] at this; have := N.ell2; omega
    · exact h0
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have hle := w3_localEnd TB v
  refine ⟨N.W3a2, N.ell2, N.w3pos, N.ellW3, hW3b, hp, N.w3D, by w3simp; omega, g.res_help, N.resW,
    g.help_addr, N.addr_pp3, by have := N.pp_top3; w3simp; omega, ?_,
    by rw [hle]; w3simp; omega,
    ?_, g.recTop_dim, by rw [hle]; w3simp; omega⟩
  · show v "ppBase" + 2 ^ (2 * v "w3") ≤ cb3 v
    have := N.pp_top3; omega
  · show rb v + (v "W3a" - 2) * v "W3b" ≤ v "recTop"
    omega

/-- where the third loop's given records lie -/
theorem w3_given (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i")) (q : Nat)
    (hq : q ∈ givenW (w3v TB v)) :
    (rb v ≤ q ∧ q < rb v + (v "W3a" - 2) * v "W3b") ∨ (cb3 v ≤ q ∧ q < mzB (w3v TB v)) := by
  have L := w3_layout TB v N hp
  have hle := w3_localEnd TB v
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  have ht' := List.mem_range.mp ht
  rcases HoareLoop3Coherent.recPos_region (w3v TB v) L t ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [h2]
    unfold savedN at h1
    w3simp at h1
    exact ⟨Nat.le_add_right _ _, by show rb v + t < _; omega⟩
  · right
    have hmem : recPosV (w3v TB v) t ∈ tripsW (w3v TB v) (w3v TB v "W3a" - 2) :=
      (HoareLoop3Coherent.stageW_perm (w3v TB v) L).mem_iff.mpr hq
    obtain ⟨hcb, hor⟩ := HoareLoop3Coherent.tripsW_ge_cb (w3v TB v) L _ le_rfl _ hmem
    rw [hle] at hor h2
    rcases hor with h | h
    · exact ⟨hcb, h⟩
    · omega

/-- the third loop's geometry on the unit -/
theorem w3_geo (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i")) :
    L3Geo (w3v TB v) := by
  have L := w3_layout TB v N hp
  have g := N.geo
  have hle := w3_localEnd TB v
  have gr := HoareLoop3FinalReadout.geometry (w3v TB v) L
  have hsp := HoareLoop3Coherent.span_eq (w3v TB v) L
  have := g.exp_dlog; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.addr_top; have := g.top_dim; have := g.top_cb
  have := g.recs_fit; have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hr := rb_ge' v g
  have hc : cb4 v ≤ v "cb" + pW v := by unfold cb4 cb3 cb2 pW; omega
  have : v "cb" ≤ cb3 v := by unfold cb3 cb2; omega
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have hmz : mzB (w3v TB v) + (v "ell" + 1) = cb4 v := by
    rw [← hle]; exact gr.2.1
  refine ⟨HoareLoop3Coherent.givenW_nodup (w3v TB v) L, gr.2.2, ?_, fun q hq ↦ ?_, fun q h1 h2 ↦ ?_,
    fun q hq ↦ ?_, ?_, ?_, ?_, ?_⟩
  · show mzB (w3v TB v) + (v "ell" + 1) ≤ w3v TB v "cb" + spanN (w3v TB v)
    rw [hsp, hle, hmz]
  · rcases w3_given TB v N hp q hq with h | h
    · left; exact ⟨h.1, by show q < rb v + (v "W3a" - 2) * v "W3b"; exact h.2⟩
    · right; exact ⟨h.1, h.2⟩
  · have ht : q - rb v < nRec (w3v TB v) := by
      show q - rb v < (v "W3a" - 2) * (v "W3b" + (v "ell" + 1))
      have : (v "W3a" - 2) * v "W3b" ≤ (v "W3a" - 2) * (v "W3b" + (v "ell" + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      change rb v ≤ q at h1
      change q < rb v + (v "W3a" - 2) * v "W3b" at h2
      omega
    refine List.mem_map.mpr ⟨q - rb v, List.mem_range.mpr ht, ?_⟩
    rw [HoareLoop3Coherent.recPos_slot (w3v TB v) L _ (by
      show q - rb v < (v "W3a" - 2) * v "W3b"
      change rb v ≤ q at h1
      change q < rb v + (v "W3a" - 2) * v "W3b" at h2
      omega)]
    change rb v + (q - rb v) = q
    change rb v ≤ q at h1
    omega
  · show q < v "dim"
    rcases w3_given TB v N hp q hq with h | h
    · omega
    · have : mzB (w3v TB v) ≤ cb4 v := by omega
      omega
  · show v "resBase" + 3 * (v "ell" + 1) ≤ v "helpBase"; omega
  · show v "helpBase" ≤ v "addrBase"; omega
  · show v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") ≤ v "dim"
    have := N.w3D; omega
  · show cb3 v ≤ v "dim"
    have : cb3 v ≤ cb4 v := by unfold cb4; omega
    omega

#verify_clean w3_layout
#verify_clean w3_given
#verify_clean w3_geo

end FormalRV.Audit.AliceBob.Semantic.OnePrime
