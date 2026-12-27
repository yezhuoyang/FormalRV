import FormalRV.Audit.AliceBob.Semantic.OnePrime.Rel2
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeRestsB

/-!
# The record bands of the third loop and its reversal on the `abOnePrime` unit

This module locates the wires the third loop and the reverse third loop forget on the `abOnePrime` unit,
from the unit's scalar facts `ABNum`: the third loop forgets wires of its record span only (`rest3`) and
never one of its given records (`rest3_given`); the reverse third loop forgets wires of its record band
only and never a forward record (`rest5`); and the records the unit holds before the reverse third loop
are that loop's spectators (`B4_spectU3`).

It follows Gidney2025's `Stages/OnePrimeRestsB` (`rest3`, `rest3_given`, `rest5`) and the lemma
`B4_spectU3` of its `Body/OnePrimeChain`, which state the same facts from `OPNum`. The two calls are
`gOnePrime`'s, on the same arguments and record bands, so the call values `w3v`, `w5v`, the bases
`cb3`, ..., `cb6` and the lemmas `l3_rest_span`, `given_outWires`, `u3_rest`, `u3_slot`, `u3_flag` are
Gidney2025's. The relations `w3_rel`, `w3_geo` and `w5_rel` are those of `Rel` and `Rel2`, which read
neither of the two bounds `ABNum` weakens. The first loop and the two reduction gadgets forget the
bands Gidney2025's `rest1`, `rest2` and `rest6` state, which take no scalar fact of the unit.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Coherent (givenW outWires endN spanN)
open HoareUnloop3Coherent (draftTop tpOutKet tpFuel CWFN l3Defs)
open HoareLoop4LawNumeric (bind_values)
open FormalRV.QParamSpec.BasisForget (mem_restWires)

/-- the third loop forgets wires of its record span only -/
theorem rest3 (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i")) (x : Nat)
    (hx : x ∈ restWires (v "dim") (outWires (w3v TB v))) : cb3 v ≤ x ∧ x < cb4 v := by
  have R := w3_rel TB v N hp
  have e := l3_rest_span (w3v TB v) x hx
  have hs := R.span
  unfold endN at e
  rw [show w3v TB v "cb" = cb3 v from rfl, hs] at e
  exact e

/-- the third loop's given records are never among its forgotten wires -/
theorem rest3_given (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i"))
    (x : Nat) (hx : x ∈ restWires (v "dim") (outWires (w3v TB v))) : x ∉ givenW (w3v TB v) :=
  fun hg ↦ (mem_restWires _ _ x hx).2 (given_outWires (w3_geo TB v N hp) x hg)

/-- the reverse third loop forgets wires of its record band only, never a forward record -/
theorem rest5 (F : Nat) (cc5 : Ctx) (TB : Tables) (v : String → Nat) (N : ABNum v)
    (hp : 2 ≤ TB.pr (v "i")) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv5 : ∀ s, cc5.lookupVar s = (w5v TB v s : ℂ))
    (ht5 : ∀ n, cc5.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb5 : ∀ n, cc5.lookupArr "Tbar" n = (tb n : ℂ)) (hT5 : TB.At cc5)
    (hr5 : ∀ (m : Nat) α, SProp'.holds l3Defs (tpFuel F (Symbolic.Env.update (w5v TB v) "rec" m))
      (ampC (cc5.withVar "rec" (m : ℂ)) α) draftTop.requires) (x : Nat)
    (hx : x ∈ restWires (w5v TB v "dim") (Ket.wires l3Defs (tpFuel F (w5v TB v)) cc5 tpOutKet)) :
    (cb5 v ≤ x ∧ x < cb6 v) ∧ x ∉ givenW (w3v TB v) := by
  have hv0 := bind_values cc5 (w5v TB v) hv5 "rec" 0
  have hva (α : ℕ → ℂ) : ∀ s, (ampC (cc5.withVar "rec" ((0 : Nat) : ℂ)) α).lookupVar s =
      (Symbolic.Env.update (w5v TB v) "rec" 0 s : ℂ) := fun s ↦ hv0 s
  have ht0 : ∀ n, (cc5.withVar "rec" ((0 : Nat) : ℂ)).lookupArr "Tanf" n =
      (arrAt aenv "Tanf" n : ℂ) := fun n ↦ by
    simpa [Ctx.withVar, Ctx.lookupArr] using! ht5 n
  have hb0 : ∀ n, (cc5.withVar "rec" ((0 : Nat) : ℂ)).lookupArr "Tbar" n = (tb n : ℂ) :=
    fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! hb5 n
  have NT := HoareUnloop3Coherent.top_num (F + 2 * w5v TB v "W3a" + 2 * w5v TB v "W3b" + 31) _
    (Symbolic.Env.update (w5v TB v) "rec" 0) _ tb (hva 0) (fun n ↦ ht0 n) (fun n ↦ hb0 n) TB hT5
    (hr5 0 0)
  obtain ⟨a1, a2, a3, -⟩ := HoareUnloop3Coherent.top_all _ _ tb NT
  have ha : 2 ≤ w5v TB v "W3a" := a3
  have htop0' : CWFN (Symbolic.Env.update (w5v TB v) "rec" 0) +
      HoareUnloop3RecordSource.fourthWidth (Symbolic.Env.update (w5v TB v) "rec" 0) ≤
      Symbolic.Env.update (w5v TB v) "rec" 0 "cb" := by have := NT.rs.top; omega
  have htop0 : CWFN (w5v TB v) + HoareUnloop3RecordSource.fourthWidth (w5v TB v) ≤
      w5v TB v "cb" := htop0'
  have hcap' : TB.pr (Symbolic.Env.update (w5v TB v) "rec" 0 "i") ≤
      2 ^ (Symbolic.Env.update (w5v TB v) "rec" 0 "W3b" *
        Symbolic.Env.update (w5v TB v) "rec" 0 "w3") :=
    le_trans NT.rs.p_le (Nat.pow_le_pow_right (by norm_num) NT.rs.ell_le)
  have hcap : TB.pr (w5v TB v "i") ≤ 2 ^ (w5v TB v "W3b" * w5v TB v "w3") := hcap'
  have hp1 : 1 < TB.pr (w5v TB v "i") := by show 1 < TB.pr (v "i"); omega
  set G := tpFuel F (w5v TB v) - 1 with hGdef
  have hG : tpFuel F (w5v TB v) = G + 1 := by
    rw [hGdef]
    unfold tpFuel HoareUnloop3Coherent.rsFuel HoareUnloop3Coherent.roundFuel
      FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel
    omega
  have hGF : 2 * w5v TB v "W3a" + 2 * w5v TB v "W3b" + 30 ≤ G := by
    rw [hGdef]
    unfold tpFuel HoareUnloop3Coherent.rsFuel HoareUnloop3Coherent.roundFuel
      FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel
    omega
  obtain ⟨h1, h2⟩ := u3_rest F (w5v TB v) ha htop0 TB hp1 hcap cc5 hv5 hT5 G hG hGF x hx
  have U := w5_rel TB v N hp
  have htop : HoareUnloop3Coherent.topW (w5v TB v) = u3W v := by
    show (v "W3a" - 2) * (2 * v "W3b" * (2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1) + 5 * v "ell" +
      5 + 2 * (2 ^ v "w3" - v "w3" - 1))) + (2 * v "ell" + 2 + 2 * (2 ^ v "w3" - v "w3" - 1)) =
      u3W v
    unfold u3W; omega
  refine ⟨?_, fun hg ↦ h2 (U.recw ▸ hg)⟩
  have e1 : w5v TB v "cb" = cb5 v := rfl
  rw [e1, htop] at h1
  unfold cb6; omega

/-- the unit's records before the reverse third loop are its spectators -/
theorem B4_spectU3 (TB : Tables) (v : String → Nat) (N : ABNum v) (hp : 2 ≤ TB.pr (v "i"))
    (x : Nat) (hx : v "cb" ≤ x ∧ x < cb5 v) : SpectU3 (w5v TB v) x := by
  have U := w5_rel TB v N hp
  have g := N.geo
  have := g.exp_dlog; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.addr_top; have := g.top_dim; have := g.top_cb
  have := g.recs_fit; have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hr := rb_ge' v g
  have hc : cb5 v ≤ v "cb" + pW v := by unfold cb5 cb4 cb3 cb2 pW; omega
  have := U.rwn; have := U.pp_top; have := U.addr_pp; have := U.dlogw
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have p2 := Nat.two_pow_pos (2 * v "w3")
  unfold SpectU3
  rw [u3_slot v (w5v TB v) _ g U, u3_flag v (w5v TB v) _ g U, U.dim, U.help, U.ell, U.pp, U.w3,
    U.addr, U.res, U.dlog, U.W3a, show w5v TB v "cb" = cb5 v from rfl]
  omega

#verify_clean rest3
#verify_clean rest3_given
#verify_clean rest5
#verify_clean B4_spectU3

end FormalRV.Audit.AliceBob.Semantic.OnePrime
