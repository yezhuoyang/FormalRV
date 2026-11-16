import FormalRV.Audit.AliceBob.Semantic.OnePrime.BodyCom
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ChainRests
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReduceStageRun
import FormalRV.Audit.AliceBob.Semantic.OnePrime.SwapRun
import FormalRV.Audit.AliceBob.Semantic.OnePrime.Run3
import FormalRV.Audit.AliceBob.Semantic.OnePrime.Loop4
import FormalRV.Audit.AliceBob.Semantic.OnePrime.Run5
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ValuesPark

/-!
# The `abOnePrime` body on its master family

This module runs the lowered body of `abOnePrime` (`abBody`) on its master family, call by call: the
eight calls' stages composed on the branch invariant, the third loop's records merged, and the state left
once every call's records are forgotten. `ab_one_prime_chain` states that each member then holds the next
prime's dlog word and its accumulator plus the prime's contributions, modulo `trunc`.

The calls act on the dlog word of a member `y` as follows. The first loop leaves `D1 y` and `abReduce`
leaves the reduced word `E2 y` (`run1`, `reduce_run`). The swap exchanges bit `cl` of the word, the first
quotient bit of the reduction, with the register's top bit `D + 1`, which is `0` (`swap_run`), so the
third loop, the fourth loop and the reverse third loop run at the word
`parkBit cl (D + 1) (E2 y)` (`run3_word`, `run4`, `run5_word`). At that word the residue the third loop
writes is the generator raised to the next prime's dlog word, modulo the prime (`py3_park`); it is
below the prime, hence below `2^ell`, which is what the fourth loop asks under `ell ≤ W4*w4`. The swap
again gives `E2 y` back (`swap_run_back`), and `abUnreduce` merges the third loop's records and returns
`D1 y` (`unreduce_run`).

The swaps write no record, and the two reduction gadgets forget the record bands of `gLoop2` and
`gUnloop2`, so the forgotten wires are Gidney2025's list `allRecs` and the two families are its
expressions. The fourth loop's context and `requires` are premises at the valuation `w4v' v`, whose
`ell` is one smaller.

It follows Gidney2025's `Body/OnePrimeChain` (`one_prime_chain`), with the unit's scalar facts `ABNum` in
place of `OPNum`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gL1Req gL4Req)
open HoareLoop3Coherent (BrInv givenW outWires draft l3Defs rowFuel)
open HoareUnloop3Coherent (draftTop tpOutKet tpFuel oldN)
open HoareLoop4Admission (stepSize)
open HoareLoop1Coherent (dl)

section chain
variable (TB : Tables) (v : String → Nat) (N : ABNum v) (Vv : OPVal TB v) (hp : 2 ≤ TB.pr (v "i"))
  (hpl : TB.pr (v "i") ≤ 2 ^ v "ell") (hpc : TB.pr (v "i") - 1 < 2 ^ v "cl")
  (F1 F2 F3 F4 F5 F6 : Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (cc1 : Ctx) (hv1 : ∀ s, cc1.lookupVar s = (w1v v s : ℂ))
  (ht1 : ∀ n, cc1.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT1 : TB.At cc1)
  (hr1 : ∀ α, SProp'.holds gDefs (HoareLoop1Contract.fuel F1 (w1v v))
    (HoareLoop1Contract.ampCtx cc1 (w1v v) α) gL1Req.requires)
  (c2 : Ctx) (hv2 : HoareLoop2Coherent.Values c2 (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1)
    (v "dlogBase") (cb2 v))
  (hr2 : ∀ α, SProp'.holds gDefs (HoareLoop2Coherent.fuel F2 (v "D") (v "cl")) (ampC c2 α)
    HoareLoop2Coherent.loopRow.requires)
  (cc3 : Ctx) (hv3 : ∀ s, cc3.lookupVar s = (w3v TB v s : ℂ))
  (ht3 : ∀ n, cc3.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT3 : TB.At cc3)
  (hr3 : ∀ (k : Nat) α, SProp'.holds l3Defs (rowFuel F3 (Symbolic.Env.update (w3v TB v) "rec" k))
    (ampC (cc3.withVar "rec" (k : ℂ)) α) draft.requires)
  (hrb3 : cc3.recBase = w3v TB v "top")
  (cc4 : Ctx) (hv4 : ∀ s, cc4.lookupVar s = (w4v' v s : ℂ))
  (ht4 : ∀ n, cc4.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb4 : ∀ n, cc4.lookupArr "Tbar" n = (tb n : ℂ)) (hT4 : TB.At cc4)
  (hr4 : ∀ α, SProp'.holds gDefs (HoareLoop4StepCells.fuel F4 (w4v' v)) (ampC cc4 α)
    gL4Req.requires)
  (cc5 : Ctx) (hv5 : ∀ s, cc5.lookupVar s = (w5v TB v s : ℂ))
  (ht5 : ∀ n, cc5.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb5 : ∀ n, cc5.lookupArr "Tbar" n = (tb n : ℂ)) (hT5 : TB.At cc5)
  (hr5 : ∀ (m : Nat) α, SProp'.holds HoareUnloop3Coherent.l3Defs
    (tpFuel F5 (Symbolic.Env.update (w5v TB v) "rec" m))
    (ampC (cc5.withVar "rec" (m : ℂ)) α) draftTop.requires)
  (c6 : Ctx) (hv6 : HoareUnloop2Coherent.Values c6 (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1)
    (v "dlogBase") (cb6 v))
  (hr6 : ∀ α, SProp'.holds gDefs (HoareUnloop2Coherent.fuel F6 (v "D") (v "cl")) (ampC c6 α)
    HoareUnloop2Coherent.loopRow.requires)
  (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ)
  (hS : ∀ x ∈ S, x.2.1 < 2 ^ v "m" ∧ x.2.2 < v "trunc")

include N Vv hp hpl hpc hv1 ht1 hT1 hr1 hv2 hr2 hv3 ht3 hT3 hr3 hrb3 hv4 ht4 hb4 hT4 hr4 hv5 ht5 hb5
  hT5 hr5 hv6 hr6 hS in
/-- the unit's body on its master family: once every call's records are forgotten, each
member holds the next prime's dlog word and its accumulator plus the prime's contributions,
modulo `trunc` -/
theorem ab_one_prime_chain :
    forgetRest (v "dim") (allRecs TB v F1 F2 F5 F6 cc1 c2 cc5 c6)
        (c_eval (abBody TB v aenv tb) (superOf (v "dim") S a (L0 TB v (dAf TB v)))) =
      forgetRest (v "dim") (allRecs TB v F1 F2 F5 F6 cc1 c2 cc5 c6)
        (superOf (v "dim") S a (fun x ↦ oneLab v [] x.1 x.2.1 (dAf1 TB v x.2.1)
          ((x.2.2 + accSum TB v (TB.gr (v "i") ^ dAf1 TB v x.2.1 % TB.pr (v "i")) (v "W4")) %
            v "trunc") 0 0)) := by
  unfold allRecs abBody parkCom
  simp only [c_eval_useq]
  set md := TB.pr (v "i") - 1 with hmdef
  have g := N.geo
  have R1r := w1_rel TB v N hp
  have R3r := w3_rel TB v N hp
  have G3 := w3_geo TB v N hp
  have hend3 := w3_end TB v N hp
  have U3 := w5_rel TB v N hp
  have := g.exp_dlog; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.addr_top; have := g.top_dim; have := g.top_cb
  have := g.recs_fit; have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hr := rb_ge' v g
  have hcs : v "cb" ≤ cb2 v ∧ cb2 v ≤ cb3 v ∧ cb3 v ≤ cb4 v ∧ cb4 v ≤ cb5 v ∧ cb5 v ≤ cb6 v ∧
      cb6 v + l2W v = v "cb" + pW v := by
    exact ⟨by unfold cb2; omega, by unfold cb3; omega, by unfold cb4; omega, by unfold cb5; omega,
      by unfold cb6; omega, cb6_end v⟩
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have hWpos (q : Nat) (hq : q ∈ givenW (w3v TB v)) :
      (rb v ≤ q ∧ q < rb v + (v "W3a" - 2) * v "W3b") ∨ (cb3 v ≤ q ∧ q < cb4 v) :=
    w3_given4 TB v N hp q hq
  have hWd (q : Nat) (hq : q ∈ givenW (w3v TB v)) : q < v "dim" := by
    rcases hWpos q hq with h1 | h1 <;> omega
  have R4r : L4Rel v (w4v v) (givenW (w3v TB v)) :=
    l4Rel_w4v v _ N.W4pos (by have := N.res_pad; omega) N.addr_pp4 N.pp_top4 hWpos
  have hmd : md * 2 ^ (v "D" - v "cl") ≤ 2 ^ v "D" := by
    have e : 2 ^ v "cl" * 2 ^ (v "D" - v "cl") = 2 ^ v "D" := by
      rw [← pow_add, Nat.add_sub_cancel' g.clD]
    rw [← e]; exact Nat.mul_le_mul_right _ hpc.le
  have hD1 (y : Nat) (hy : y < 2 ^ v "m") : D1 v aenv (dAf TB v) y = dAf1 TB v y :=
    D1_value F1 TB v aenv cc1 hv1 ht1 hT1 hr1 y hy
  have hS1 : ∀ x ∈ S, x.2.1 < 2 ^ v "m" ∧ dAf TB v x.2.1 < 2 ^ v "D" ∧
      dl (w1v v) (arrAt aenv "Tanf") (v "W1") (dAf TB v x.2.1) x.2.1 <
        md * 2 ^ (v "D" - v "cl") := fun x hx ↦
    ⟨(hS x hx).1, Nat.mod_lt _ (Nat.two_pow_pos _), by
      show D1 v aenv (dAf TB v) x.2.1 < _
      rw [hD1 _ (hS x hx).1]; exact Vv.dla _ (hS x hx).1⟩
  -- the residue the third loop writes at the word with the first quotient bit parked
  have hres (x : Nat × Nat × Nat) (hx : x ∈ S) :
      oldN TB (v "w3") (v "i") (parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1))
        (v "W3a" - 2) = TB.gr (v "i") ^ dAf1 TB v x.2.1 % TB.pr (v "i") :=
    py3_park TB v aenv Vv N hpc x.2.1 (hS x hx).1 (hD1 _ (hS x hx).1)
  have hrw : ∀ x ∈ S,
      oldN TB (v "w3") (v "i") (parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1))
        (v "W3a" - 2) < 2 ^ v "ell" := fun x hx ↦ by
    rw [hres x hx]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hpl
  -- the wires above the workspace lie off the dlog register
  have hreg (q : Nat) (hq : v "top" ≤ q) :
      ¬ (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * (v "D" + 2)) := by omega
  have hWreg (q : Nat) (hq : q ∈ givenW (w3v TB v)) :
      ¬ (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * (v "D" + 2)) :=
    hreg q (by rcases hWpos q hq with h1 | h1 <;> omega)
  -- the first loop and `abReduce`
  have I1 := run1 (TB := TB) (v := v) (h := g) (F := F1) (aenv := aenv) (cc1 := cc1) (hv1 := hv1)
    (ht1 := ht1) (hT1 := hT1) (hr1 := hr1) (R1 := R1r) (md := md) (S := S) (a := a) (dA := dAf TB v)
    (hS := hS1) (hmd := hmd)
  have I2 := reduce_run (TB := TB) (v := v) (h := g) (F := F2) (aenv := aenv) (c2 := c2) (md := md)
    (hv2 := hv2) (hr2 := hr2) (R3 := R3r) (S := S) (a := a) (dA := dAf TB v) (hS := hS1)
    (hmd := hmd) _
    (fun x hx ↦ by
      rw [List.append_nil] at hx; exact rest1 F1 cc1 v hv1 hr1 x hx) _ I1
  have hB2 (x : Nat) (hx : x ∈ restWires (v "dim") (Ket.wires gDefs
        (HoareLoop2Coherent.fuel F2 (v "D") (v "cl")) c2
        (HoareLoop2Coherent.family HoareLoop2Coherent.output)) ++
      (restWires (v "dim") (Ket.wires gDefs (HoareLoop1Contract.fuel F1 (w1v v)) cc1
        (HoareLoop1Contract.family HoareLoop1Contract.output)) ++ [])) :
      v "cb" ≤ x ∧ x < cb3 v := by
    rcases List.mem_append.mp hx with h2 | h1
    · have := rest2 F2 c2 v md hv2 hr2 x h2; omega
    · rw [List.append_nil] at h1; have := rest1 F1 cc1 v hv1 hr1 x h1; omega
  -- the swap parks the first quotient bit on the register's top position
  have I2s := swap_run (v := v) (h := g) (Wl := givenW (w3v TB v)) (W := []) (hWl := hWreg)
    (hW := fun w hw ↦ absurd hw List.not_mem_nil)
    (hB := fun w hw ↦ by have := hB2 w hw; omega)
    (hWB := fun w _ q hq ↦ absurd hq List.not_mem_nil)
    (hWd := fun q hq ↦ absurd hq List.not_mem_nil)
    (hBd := fun q hq ↦ hreg q (by have := hB2 q hq; omega))
    (S := S) (amp := fun _ ↦ a) (zf := fun _ x ↦ x.1) (yf := fun _ x ↦ x.2.1)
    (dw := fun _ x ↦ E2 v aenv md (dAf TB v) x.2.1) (ef := fun _ x ↦ x.2.2) (rf := fun _ _ ↦ 0)
    (mf := fun _ _ ↦ 0) (B := _) (rho := _) I2
  -- the third loop at the word with the bit parked
  have I3' := run3_word (TB := TB) (v := v) (h := g) (F := F3) (aenv := aenv) (cc3 := cc3)
    (hv3 := hv3) (ht3 := ht3) (hT3 := hT3) (hr3 := hr3) (hrb3 := hrb3) (G3 := G3) (hend3 := hend3)
    (R3 := R3r) (S := S) (a := a)
    (dw := fun x ↦ parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1))
    (hp := ⟨by omega, hpl⟩) (hW3a := N.W3a2) _ hB2 _ I2s
  have I3 := brInv_keys (List.nil_append _) I3'
  have hB3 (x : Nat) (hx : x ∈ restWires (v "dim") (outWires (w3v TB v)) ++
      (restWires (v "dim") (Ket.wires gDefs (HoareLoop2Coherent.fuel F2 (v "D") (v "cl")) c2
        (HoareLoop2Coherent.family HoareLoop2Coherent.output)) ++
      (restWires (v "dim") (Ket.wires gDefs (HoareLoop1Contract.fuel F1 (w1v v)) cc1
        (HoareLoop1Contract.family HoareLoop1Contract.output)) ++ []))) :
      (v "cb" ≤ x ∧ x < cb4 v) ∧ (x < cb3 v ∨ x ∉ givenW (w3v TB v)) := by
    rcases List.mem_append.mp hx with h3 | h2
    · exact ⟨by have := rest3 TB v N hp x h3; omega, Or.inr (rest3_given TB v N hp x h3)⟩
    · have := hB2 x h2; exact ⟨by omega, Or.inl (by omega)⟩
  have hWB3 : ∀ x ∈ restWires (v "dim") (outWires (w3v TB v)) ++
      (restWires (v "dim") (Ket.wires gDefs (HoareLoop2Coherent.fuel F2 (v "D") (v "cl")) c2
        (HoareLoop2Coherent.family HoareLoop2Coherent.output)) ++
      (restWires (v "dim") (Ket.wires gDefs (HoareLoop1Contract.fuel F1 (w1v v)) cc1
        (HoareLoop1Contract.family HoareLoop1Contract.output)) ++ [])),
      ∀ q ∈ givenW (w3v TB v), q ≠ x := by
    intro x hx q hq he
    subst he
    obtain ⟨h1, h2⟩ := hB3 q hx
    rcases h2 with h2 | h2
    · rcases hWpos q hq with h3 | h3 <;> omega
    · exact h2 hq
  -- the fourth loop, whose residue is below `2^ell`
  have I4 := run4 (TB := TB) (v := v) (h := g) (F := F4) (aenv := aenv) (tb := tb) (cc4 := cc4)
    (hv4 := hv4) (ht4 := ht4) (hb4 := hb4) (hT4 := hT4) (hr4 := hr4) (R4 := R4r)
    (hl := by have := N.ell2; omega) (hres := N.ellW4) (S := S)
    (dw := fun x ↦ parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1))
    (rw := fun x ↦ oldN TB (v "w3") (v "i")
      (parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1)) (v "W3a" - 2))
    (κ3 := fun M x ↦ a x * l3κ TB (Symbolic.Env.update (w3v TB v) "rec" M)
      (parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1) % 2 ^ (v "W3a" * v "w3")))
    (hS4 := fun x hx ↦ ⟨(hS x hx).2, N.trunc_f⟩) (hrw := hrw) g.i_lt
    (by omega) (by omega) _ (fun x hx ↦ (hB3 x hx).1) hWd hWB3 _ I3
  have hB4 (x : Nat) (hx : x ∈ HoareAddNoCarryCoherent.recs (cb4 v) (v "W4" * stepSize (w4v v)) ++
      (restWires (v "dim") (outWires (w3v TB v)) ++
      (restWires (v "dim") (Ket.wires gDefs (HoareLoop2Coherent.fuel F2 (v "D") (v "cl")) c2
        (HoareLoop2Coherent.family HoareLoop2Coherent.output)) ++
      (restWires (v "dim") (Ket.wires gDefs (HoareLoop1Contract.fuel F1 (w1v v)) cc1
        (HoareLoop1Contract.family HoareLoop1Contract.output)) ++ [])))) :
      (v "cb" ≤ x ∧ x < cb5 v) ∧ ∀ q ∈ givenW (w3v TB v), q ≠ x := by
    rcases List.mem_append.mp hx with h4 | h3
    · rw [HoareAddNoCarryCoherent.mem_recs] at h4
      obtain ⟨k, hk, rfl⟩ := h4
      have hband : v "W4" * stepSize (w4v v) = HoareUnloop3RecordSource.fourthWidth v := R4r.band
      have h45 : cb5 v = cb4 v + HoareUnloop3RecordSource.fourthWidth v := rfl
      refine ⟨⟨by omega, by omega⟩, fun q hq he ↦ ?_⟩
      rcases hWpos q hq with h5 | h5 <;> omega
    · exact ⟨by have := (hB3 x h3).1; omega, fun q hq ↦ hWB3 x h3 q hq⟩
  -- the reverse third loop at the same word
  have I5 := run5_word (TB := TB) (v := v) (h := g) (F := F5) (aenv := aenv) (tb := tb)
    (cc5 := cc5) (hv5 := hv5) (ht5 := ht5) (hb5 := hb5) (hT5 := hT5) (hr5 := hr5) (U3 := U3)
    (hcb := by show cb5 v ≤ v "dim"; omega)
    (hdd := by show v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") ≤ v "dim"; have := N.w3D; omega)
    (hWR := fun x hx q hq he ↦
      (rest5 F5 cc5 TB v N hp aenv tb hv5 ht5 hb5 hT5 hr5 x hx).2 (he ▸ hq))
    (S := S) (a := a)
    (dw := fun x ↦ parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1))
    (A4 := fun x ↦ A4 TB v (oldN TB (v "w3") (v "i")
      (parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1)) (v "W3a" - 2)) x.2.2)
    (hp := ⟨by omega, hpl⟩) _
    (fun x hx ↦ by have := (hB4 x hx).1; omega) (fun x hx ↦ (hB4 x hx).2)
    (fun x hx ↦ B4_spectU3 TB v N hp x (hB4 x hx).1) _ I4
  have hB5 (x : Nat) (hx : x ∈ restWires (w5v TB v "dim") (Ket.wires HoareUnloop3Coherent.l3Defs
        (tpFuel F5 (w5v TB v)) cc5 tpOutKet) ++
      (HoareAddNoCarryCoherent.recs (cb4 v) (v "W4" * stepSize (w4v v)) ++
      (restWires (v "dim") (outWires (w3v TB v)) ++
      (restWires (v "dim") (Ket.wires gDefs (HoareLoop2Coherent.fuel F2 (v "D") (v "cl")) c2
        (HoareLoop2Coherent.family HoareLoop2Coherent.output)) ++
      (restWires (v "dim") (Ket.wires gDefs (HoareLoop1Contract.fuel F1 (w1v v)) cc1
        (HoareLoop1Contract.family HoareLoop1Contract.output)) ++ []))))) :
      (v "cb" ≤ x ∧ x < cb6 v) ∧ ∀ q ∈ givenW (w3v TB v), q ≠ x := by
    rcases List.mem_append.mp hx with h5 | h4
    · have h := rest5 F5 cc5 TB v N hp aenv tb hv5 ht5 hb5 hT5 hr5 x h5
      exact ⟨by have := h.1; omega, fun q hq he ↦ h.2 (he ▸ hq)⟩
    · exact ⟨by have := (hB4 x h4).1; omega, (hB4 x h4).2⟩
  -- the swap again gives the reduced word back
  have I5s := swap_run_back (v := v) (h := g) (Wl := givenW (w3v TB v)) (W := givenW (w3v TB v))
    (hWl := hWreg) (hW := hWd)
    (hB := fun w hw ↦ by have := (hB5 w hw).1; omega)
    (hWB := fun w hw q hq ↦ (hB5 w hw).2 q hq) (hWd := hWreg)
    (hBd := fun q hq ↦ hreg q (by have := (hB5 q hq).1; omega))
    (S := S) (amp := fun M x ↦ κrec (w3v TB v) M * a x) (zf := fun _ x ↦ x.1)
    (yf := fun _ x ↦ x.2.1) (dw := fun _ x ↦ E2 v aenv md (dAf TB v) x.2.1)
    (ef := fun _ x ↦ A4 TB v (oldN TB (v "w3") (v "i")
      (parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1)) (v "W3a" - 2)) x.2.2)
    (rf := fun _ _ ↦ 0) (mf := fun M _ ↦ M) (B := _) (rho := _) I5
  -- the records merge, and `abUnreduce` returns the dlog word
  have I6 := unreduce_run (TB := TB) (v := v) (h := g) (F := F6) (aenv := aenv) (c6 := c6)
    (md := md) (hv6 := hv6) (hr6 := hr6) (R3 := R3r) (S := S) (a := a) (dA := dAf TB v)
    (hS := hS1) (hmd := hmd)
    (A4 := fun x ↦ A4 TB v (oldN TB (v "w3") (v "i")
      (parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1)) (v "W3a" - 2)) x.2.2) _
    (fun x hx ↦ (hB5 x hx).1) (fun x hx q hq ↦ (hB5 x hx).2 q hq) hWd _ I5s
  have hbr := I6.br 0 (by simp)
  rw [HoareLoop1Coherent.keyBranch_nil] at hbr
  refine hbr.trans ?_
  congr 1
  refine HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun x _ ↦ rfl) (fun x hx q _ ↦ ?_)
  obtain ⟨hy, ha⟩ := hS x hx
  show oneLab v [] x.1 x.2.1 (D1 v aenv (dAf TB v) x.2.1)
      (A4 TB v (oldN TB (v "w3") (v "i")
        (parkBit (v "cl") (v "D" + 1) (E2 v aenv md (dAf TB v) x.2.1)) (v "W3a" - 2)) x.2.2)
      0 0 q = _
  rw [hD1 _ hy, A4_value TB v _ _ ha, hres x hx]

end chain

#verify_clean ab_one_prime_chain

end FormalRV.Audit.AliceBob.Semantic.OnePrime
