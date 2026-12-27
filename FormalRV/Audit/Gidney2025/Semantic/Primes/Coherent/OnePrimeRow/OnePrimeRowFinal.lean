import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeRowBlock

/-!
# The framed `gOnePrime` row at the unit's body

This module proves that the framed `gOnePrime` row holds at the unit's body: the `assumes` family is the
master family on input, the body carries it call by call, and once this prime's records are forgotten the
state is the `ensures` family. `op_blockAt` gives the row at one context, `op_block` the row at the unit's
body from its callees' parsed rows, and `op_row` the resulting row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (mem_restWires)
open ResourceProof (gDefs)
open HoareLoop3Coherent (givenW)
open HoareLoop4Admission (stepSize)

/-- the input label clears the given records it names -/
theorem L0_eq (TB : Tables) (v : String → Nat) (N : OPNum v) (hp : 2 ≤ TB.pr (v "i")) (x : Nat × Nat × Nat) :
    L0 TB v (dAf TB v) x = oneLab v [] x.1 x.2.1 (dAf TB v x.2.1) x.2.2 0 0 := by
  funext q
  unfold L0 oneLab
  by_cases hq : q ∈ givenW (w3v TB v)
  · have g := N.geo
    have := g.exp_dlog; have := g.dlog_acc; have := g.acc_res; have := g.res_help
    have := g.help_addr; have := g.addr_top; have := g.top_cb; have := g.rb_top
    have hb := one_prime_band v g; have hrb := rb_ge' v g
    have h3 : v "cb" ≤ cb3 v := by unfold cb3 cb2; omega
    have h4 : cb4 v ≤ v "cb" + pW v := by unfold pW cb4 cb3 cb2; omega
    have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
    have hbd := w3_given4 TB v N hp q hq
    simp only [hq, ite_true, Nat.zero_testBit, List.not_mem_nil, ↓reduceIte]
    rcases hbd with h | h <;> simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · simp only [hq, List.not_mem_nil, ↓reduceIte]

section row
variable (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (unitFuel F v) c oprow.requires)
include hv hr

theorem unit_num : OPNum v :=
  op_num (unitFuel F v - 1) c v hv (by
    rw [Nat.sub_add_cancel (by have := unitFuel_two F v; omega)]; exact hr)

theorem fuel_room : 2 * v "i" + v "W1" + v "w1" + v "w4" + 21 ≤ unitFuel F v := by
  unfold unitFuel opFuel ovh; omega

include hT in
/-- the `assumes` column is the master family before the body -/
theorem in_density :
    Ket.toVec gDefs (unitFuel F v) c (v "dim") (ofam oIn) *
        (Ket.toVec gDefs (unitFuel F v) c (v "dim") (ofam oIn))ᴴ =
      superOf (v "dim") (OS v) (oamp c v) (L0 TB v (dAf TB v)) := by
  have N := unit_num F c v hv hr
  obtain ⟨hp, -, -⟩ := op_p _ (unitFuel_two F v) c TB v hv hT hr
  rw [ofam_vector _ c v hv oIn oIn_basis, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  rw [L0_eq TB v N hp x]
  exact in_basis _ c TB v hv hT N x (by have := fuel_room F c v hv hr; omega) ((mem_OS v x).mp hx).1

include hT in
/-- the `ensures` column is the master family after the body -/
theorem out_density :
    Ket.toVec gDefs (unitFuel F v) c (v "dim") (ofam oOut) *
        (Ket.toVec gDefs (unitFuel F v) c (v "dim") (ofam oOut))ᴴ =
      superOf (v "dim") (OS v) (oamp c v) (outLabel TB v) := by
  have N := unit_num F c v hv hr
  obtain ⟨hp, -, -⟩ := op_p _ (unitFuel_two F v) c TB v hv hT hr
  rw [ofam_vector _ c v hv oOut oOut_basis, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  exact out_basis _ c TB v hv hT (by omega) N x (fuel_room F c v hv hr) ((mem_OS v x).mp hx).1
    (op_trunc_pos _ (unitFuel_two F v) c v hv hr)

/-- the `assumes` names every wire -/
theorem in_names_all : restWires (v "dim") (Ket.wires gDefs (unitFuel F v) c (ofam oIn)) = [] := by
  have N := unit_num F c v hv hr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  exact hno (ofam_wires_of _ (unitFuel_two F v) c v hv hr oIn q
    (oIn_covers _ c v hv N (0, 0, 0) (by have := unitFuel_two F v; omega) q hlt))

include ht hb hT in
/-- every record the calls forget is this prime's -/
theorem unitRecs_mem (w : Nat) (hw : w ∈ unitRecs F c TB v) :
    (v "cb" ≤ w ∧ w < v "cb" + pW v) ∨ (rb v ≤ w ∧ w < rb v + rs v) := by
  have N := unit_num F c v hv hr
  have h2 := unitFuel_two F v
  obtain ⟨hp, -, -⟩ := op_p _ h2 c TB v hv hT hr
  have g := N.geo
  have hc := cb6_end v
  have hcs : v "cb" ≤ cb2 v ∧ cb2 v ≤ cb3 v ∧ cb3 v ≤ cb4 v ∧ cb4 v ≤ cb5 v ∧ cb5 v ≤ cb6 v := by
    exact ⟨by unfold cb2; omega, by unfold cb3; omega, by unfold cb4; omega, by unfold cb5; omega,
      by unfold cb6; omega⟩
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have hband : v "W4" * stepSize (w4v v) = HoareUnloop3RecordSource.fourthWidth v := (w4_rel TB v N hp).band
  have h45 : cb5 v = cb4 v + HoareUnloop3RecordSource.fourthWidth v := rfl
  unfold unitRecs allRecs at hw
  simp only [List.mem_append, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h | h
  · have := rest6 _ (ctx2 TB c v (cb6 v)) v _ (ctx6_Values TB c v hv _)
      (fun α ↦ by rw [fuel6 F v]; exact req6 _ h2 c TB v hv hT N hr α) w h
    omega
  · rcases w3_given4 TB v N hp w h with h' | h' <;> omega
  · have := (rest5 _ (ctx5 TB c v) TB v N hp aenv tb (ctx5_values TB c v hv)
      (fun n ↦ by simpa [ctx5, Ctx.withVar, Ctx.lookupArr] using! ht n)
      (fun n ↦ by simpa [ctx5, Ctx.withVar, Ctx.lookupArr] using! hb n) hT
      (fun m α ↦ by rw [fuel5 F TB v m]; exact req5 _ h2 c TB v hv hT N hr m α) w h).1
    omega
  · rw [HoareAddNoCarryCoherent.mem_recs] at h
    obtain ⟨k, hk, rfl⟩ := h
    omega
  · have := rest3 TB v N hp w h
    omega
  · have := rest2 _ (ctx2 TB c v (cb2 v)) v _ (ctx2_Values TB c v hv _)
      (fun α ↦ by rw [fuel2 F v]; exact req2 _ h2 c TB v hv hT N hr α) w h
    omega
  · have := rest1 _ (ctx1 c v) v (ctx1_values c v hv)
      (fun α ↦ by rw [fuel1 F v]; exact req1 _ c v hv N hr α) w h
    omega

include ht hb hT in
/-- the framed `gOnePrime` row at one context, from the unit's body -/
theorem op_blockAt : BlockAt oprow gDefs (unitFuel F v) c (v "dim") (body TB v aenv tb) := by
  have N := unit_num F c v hv hr
  have g := N.geo
  have := g.rb_top; have := g.recTop_dim
  have hb' := one_prime_band v g; have hrb := rb_ge' v g
  have h2 := unitFuel_two F v
  intro ρ hρ
  have hin : ρ = superOf (v "dim") (OS v) (oamp c v) (L0 TB v (dAf TB v)) := by
    have h' := hρ
    unfold AssertionHolds at h'
    rw [oprow_assumes] at h'
    have e := (satisfiesKetStab_eq_full _ _ _ _ _ ρ (in_names_all F c v hv hr)).mp h'
    rw [e]
    exact in_density F c TB v hv hT hr
  show postHolds gDefs (unitFuel F v) c (v "dim") oprow.ensures oprow.ensures
    (c_eval (body TB v aenv tb) ρ)
  rw [oprow_ensures]
  change satisfiesKetStab gDefs (unitFuel F v) c (v "dim") (ofam oOut)
    (c_eval (body TB v aenv tb) ρ)
  unfold satisfiesKetStab
  dsimp only
  have hmem := unitRecs_mem F c TB v aenv tb hv ht hb hT hr
  have hfit : ∀ w ∈ unitRecs F c TB v, w < v "dim" := fun w hw ↦ by
    rcases hmem w hw with h | h <;> omega
  have hsub : ∀ w ∈ unitRecs F c TB v,
      w ∈ restWires (v "dim") (Ket.wires gDefs (unitFuel F v) c (ofam oOut)) := by
    intro w hw
    simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨hfit w hw, fun hm ↦ ?_⟩
    obtain ⟨x, hq⟩ := ofam_wires_sub _ h2 c v hv hr oOut w hm
    have hno := ((oOut_mem _ c v hv N x (by omega) w).mp hq).2
    rcases hmem w hw with h | h
    · exact hno.1 h
    · exact hno.2 h
  rw [out_density F c TB v hv hT hr, ← forgetRest_absorb_subset _ _ _ hsub hfit,
    ← forgetRest_absorb_subset _ _ _ hsub hfit (superOf _ _ _ _), hin]
  exact congrArg _ (one_prime_run F c TB v aenv tb hv ht hb hT hr (OS v) (oamp c v) (fun x hx ↦
    ((mem_OS v x).mp hx).2))

end row

/-- the framed `gOnePrime` row at the unit's body, from its callees' parsed rows -/
theorem op_block (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    Block oprow gDefs (unitFuel F v) c (v "dim") (body TB v aenv tb) := by
  unfold Block
  rw [oprow_binders]
  intro α hr
  exact op_blockAt F _ TB v aenv tb (fun s ↦ by simpa [Ctx.lookupVar] using! hv s)
    (fun n ↦ by simpa [Ctx.lookupArr] using! ht n) (fun n ↦ by simpa [Ctx.lookupArr] using! hb n) hT hr

theorem op_row (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    SourceRow oprow gDefs (unitFuel F v) c (v "dim") (body TB v aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ oprow_given).mpr (op_block F c TB v aenv tb hv ht hb hT)

end FormalRV.Audit.Gidney2025.OnePrimeFramed
