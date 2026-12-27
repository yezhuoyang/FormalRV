import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupCoherent
import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupPPValue
import FormalRV.QParamSpec.Basis.BasisAct
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.QParamSpec.QParam.QParamCtxCongr

/-!
# Writers of the coherent lookup source row

This module interprets the coherent lookup's actual source writers using the maintained ANF evaluator. At
spectator scope the family is `Σ z < 2^dim . Σ addr < 2^a . Σ y < 2^W . α(z + 2^dim*(addr + 2^a*y))`:
the register word `z` on every wire outside the record band (`spect`, the two slices written first), the
three bands overwriting it (`label`), the record band clean on entry (`labelIn`) and unnamed on exit.
`layout_of_requires` and `requires_of_layout` relate the source guard to the caller geometry `Layout`,
and `writers_value`, `family_vector` and `family_density` evaluate the writers and the family. A
coherent parent presents its entangled superposition to this row; a per-basis consumer reads cells off it
one basis input at a time, the input's own bits being its spectator word.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.HoareLookupWriters

open scoped BigOperators Classical
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.QParamSpec.BasisTransport
open LookupPP AnfFold
open ResourceProof (gDefs)

def names : List String := ["a", "W", "addrBase", "ppBase", "posBase", "posStride", "tOff",
  "cb", "dim"]
def Values (c : Ctx) (v : String → Nat) : Prop :=
  ∀ name ∈ names, c.lookupVar name = (v name : ℂ)

/-- Bind the lookup's scalar arguments while retaining caller arrays and amplitudes. -/
def argumentCtx (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := names.map (fun s ↦ (s, (v s : ℂ))) ++ c.vars }

theorem argumentCtx_values (c : Ctx) (v : String → Nat) :
    Values (argumentCtx c v) v := by
  intro s hs
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [argumentCtx, names, Ctx.lookupVar]

theorem Values.with_sums {c : Ctx} {v : String → Nat} (h : Values c v) (z a y : ℂ) :
    Values (((c.withVar "z" z).withVar "addr" a).withVar "y" y) v := by
  intro name hn
  have hz : name ≠ "z" := by intro he; subst name; simp [names] at hn
  have ha : name ≠ "addr" := by intro he; subst name; simp [names] at hn
  have hy : name ≠ "y" := by intro he; subst name; simp [names] at hn
  simpa [Ctx.withVar, Ctx.lookupVar, hz, ha, hy, Ne.symm hz, Ne.symm ha, Ne.symm hy]
    using! h name hn

theorem Values.bind {c : Ctx} {v : String → Nat} (h : Values c v) (z a y : Nat) :
    Values (((c.withVar "z" (z : ℂ)).withVar "addr" (a : ℂ)).withVar "y" (y : ℂ)) v :=
  h.with_sums z a y

abbrev records (v : String → Nat) : Nat := 2 ^ v "a" - v "a" - 1
abbrev recEnd (v : String → Nat) : Nat := v "cb" + records v
def fuel (F : Nat) (v : String → Nat) : Nat :=
  F + anfFuel (v "a") (v "W") (2 ^ v "a") + 2 + (v "W" + 1)

structure Layout (v : String → Nat) : Prop where
  address_pos : 0 < v "a"
  word_pos : 0 < v "W"
  stride_pos : 0 < v "posStride"
  data_address : v "posBase" + v "posStride" * v "W" ≤ v "addrBase"
  address_product : v "addrBase" + v "a" ≤ v "ppBase"
  product_records : v "ppBase" + 2 ^ v "a" ≤ v "cb"
  records_fit : v "cb" + records v ≤ v "dim"

theorem layout_of_requires (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hr : SProp'.holds gDefs F c gLookupPPReq.requires) : Layout v := by
  have vv (s : String) (hs : s ∈ names) := valN_var gDefs F c s (v s) (hv s hs)
  obtain ⟨ha, hW, hst, hpa, hap, _, hfit, hpc⟩ := lookupPP_bounds_of_requires F c
    (v "dim") (v "a") (v "W") (v "addrBase") (v "ppBase") (v "posBase")
    (v "posStride") (v "cb") (vv _ (by simp [names])) (vv _ (by simp [names]))
    (vv _ (by simp [names])) (vv _ (by simp [names])) (vv _ (by simp [names]))
    (vv _ (by simp [names])) (vv _ (by simp [names])) (vv _ (by simp [names])) hr
  exact ⟨ha, hW, hst, hpa, hap, hpc, hfit⟩

/-- Caller geometry discharges every clause of the callee's actual source guard. -/
theorem requires_of_layout (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) : SProp'.holds gDefs F c gLookupPPReq.requires := by
  have hp := valN_pow gDefs F c (.lit 2) (.var "a") 2 (v "a")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv _ (by simp [names])))
  have hw : v "a" ≤ 2 ^ v "a" := Nat.le_of_lt Nat.lt_two_pow_self
  have hr : 1 ≤ v "cb" + 2 ^ v "a" - v "a" := by
    have : v "a" + 1 ≤ 2 ^ v "a" := Nat.lt_two_pow_self
    omega
  rw [lp_requires]
  simp only [lpRequires, SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any,
    evalF_sub_any, hp, evalF_var_any, evalF_lit_any,
    hv "a" (by simp [names]), hv "W" (by simp [names]),
    hv "posBase" (by simp [names]), hv "posStride" (by simp [names]),
    hv "addrBase" (by simp [names]), hv "ppBase" (by simp [names]),
    hv "cb" (by simp [names]), hv "dim" (by simp [names]),
    ← Nat.cast_mul, ← Nat.cast_add,
    ← Nat.cast_sub (show v "a" ≤ v "cb" + 2 ^ v "a" by omega),
    ← Nat.cast_sub hr, toI_natCast]
  have ha := h.address_pos
  have hW := h.word_pos
  have hs := h.stride_pos
  have hd := h.data_address
  have hap := h.address_product
  have hpc := h.product_records
  have hf := h.records_fit
  have hn : v "cb" + 2 ^ v "a" - v "a" - 1 = v "cb" + records v := by
    unfold records
    have : v "a" + 1 ≤ 2 ^ v "a" := Nat.lt_two_pow_self
    omega
  exact ⟨by omega, by omega, by omega, by exact_mod_cast hd,
    by exact_mod_cast hap, by exact_mod_cast (hpc.trans ((Nat.le_add_right _ _).trans hf)),
    by rw [hn]; exact_mod_cast hf, by exact_mod_cast hpc⟩

/-! ### the two-band basis state (per-basis consumers) -/

noncomputable def state (v : String → Nat) (a y : Nat) : Nat → Bool :=
  writeBits (strideWires (v "posBase") (v "posStride") (v "W")) y
    (writeBits (strideWires (v "addrBase") 1 (v "a")) a (fun _ ↦ false))

theorem state_address (v : String → Nat) (h : Layout v) (a y j : Nat) (hj : j < v "a") :
    state v a y (v "addrBase" + j) = a.testBit j := by
  rw [state, writeBits_stride_off _ _ _ _ _ _ (by
    intro i hi
    have := Nat.mul_lt_mul_of_pos_left hi h.stride_pos
    have := h.data_address
    omega)]
  simpa only [Nat.one_mul] using! writeBits_stride_at (v "addrBase") 1 a (by omega)
    (v "a") (fun _ ↦ false) j hj

theorem state_position (v : String → Nat) (h : Layout v) (a y j : Nat) (hj : j < v "W") :
    state v a y (v "posBase" + v "posStride" * j) = y.testBit j :=
  writeBits_stride_at _ _ _ h.stride_pos _ _ _ hj

theorem state_off (v : String → Nat) (a y q : Nat)
    (hp : ∀ j < v "W", q ≠ v "posBase" + v "posStride" * j)
    (ha : ∀ j < v "a", q ≠ v "addrBase" + j) : state v a y q = false := by
  rw [state, writeBits_stride_off _ _ _ _ _ _ hp,
    writeBits_stride_off _ _ _ _ _ _ (by simpa only [Nat.one_mul] using! ha)]

theorem state_above (v : String → Nat) (h : Layout v) (a y q : Nat)
    (hq : v "ppBase" ≤ q) : state v a y q = false := by
  have hpa := h.data_address
  have hap := h.address_product
  apply state_off
  · intro j hj
    have := Nat.mul_lt_mul_of_pos_left hj h.stride_pos
    omega
  · intro j hj; omega

/-! ### the family member: the spectator word, the three bands over it -/

/-- the register word on every wire outside the record band -/
noncomputable def spect (v : String → Nat) (z : Nat) : Nat → Bool :=
  writeBits (strideWires (recEnd v) 1 (v "dim" - recEnd v)) (z >>> recEnd v)
    (writeBits (strideWires 0 1 (v "cb")) z (fun _ ↦ false))

/-- Split spectator words outside an arbitrary discarded interval. -/
theorem split_spectator_at (dim lo hi z q : Nat) (hspan : lo ≤ hi) (hq : q < dim)
    (hout : q < lo ∨ hi ≤ q) :
    writeBits (strideWires hi 1 (dim - hi)) (z >>> hi)
      (writeBits (strideWires 0 1 lo) z (fun _ ↦ false)) q = z.testBit q := by
  rcases hout with hlo | hhi
  · rw [writeBits_stride_off _ _ _ _ _ _ (by intro i hi; omega), strideWires_zero_one,
      writeBits_range, ite_eq_left hlo]
  · obtain ⟨j, rfl⟩ : ∃ j, q = hi + j := ⟨q - hi, by omega⟩
    rw [show hi + j = hi + 1 * j by ring,
      writeBits_stride_at _ _ _ (by omega) _ _ _ (by omega), Nat.testBit_shiftRight,
      Nat.one_mul]

theorem split_spectator_inside (dim lo hi z q : Nat) (hq : lo ≤ q ∧ q < hi) :
    writeBits (strideWires hi 1 (dim - hi)) (z >>> hi)
      (writeBits (strideWires 0 1 lo) z (fun _ ↦ false)) q = false := by
  rw [writeBits_stride_off _ _ _ _ _ _ (by intro i hi; omega), strideWires_zero_one,
    writeBits_range, ite_eq_right (by omega)]

theorem spect_at (v : String → Nat) (z q : Nat) (hq : q < v "dim")
    (hout : q < v "cb" ∨ recEnd v ≤ q) : spect v z q = z.testBit q :=
  split_spectator_at _ _ _ z q (Nat.le_add_right _ _) hq hout

theorem spect_rec (v : String → Nat) (z q : Nat) (hq : v "cb" ≤ q ∧ q < recEnd v) :
    spect v z q = false := split_spectator_inside _ _ _ z q hq

#verify_clean split_spectator_at
#verify_clean split_spectator_inside

/-- a `|0⟩` band: `basisOf` of a `ketConst false` -/
noncomputable def clearBand (ws : List Nat) (f : Nat → Bool) : Nat → Bool :=
  ws.foldl (fun g w ↦ setAt g w false) f

theorem clearBand_mem (ws : List Nat) (f : Nat → Bool) (q : Nat) (hq : q ∈ ws) :
    clearBand ws f q = false := foldl_setAtBit_mem false ws f q hq

theorem clearBand_notMem (ws : List Nat) (f : Nat → Bool) (q : Nat) (hq : q ∉ ws) :
    clearBand ws f q = f q := foldl_setAtBit_notMem false ws f q hq

/-- the family member at `(z, addr, y)` with the target band at `y` -/
noncomputable def label (v : String → Nat) (z addr y : Nat) : Nat → Bool :=
  clearBand (strideWires (v "ppBase") 1 (2 ^ v "a"))
    (writeBits (strideWires (v "posBase") (v "posStride") (v "W")) y
      (writeBits (strideWires (v "addrBase") 1 (v "a")) addr (spect v z)))

/-- the member on entry: the record band clean as well -/
noncomputable def labelIn (v : String → Nat) (z addr y : Nat) : Nat → Bool :=
  clearBand (strideWires (v "cb") 1 (records v)) (label v z addr y)

theorem label_pp (v : String → Nat) (z addr y S : Nat) (hS : S < 2 ^ v "a") :
    label v z addr y (v "ppBase" + S) = false :=
  clearBand_mem _ _ _ ((mem_stride1 _ _ _).mpr ⟨by omega, by omega⟩)

theorem label_position (v : String → Nat) (h : Layout v) (z addr y j : Nat) (hj : j < v "W") :
    label v z addr y (v "posBase" + v "posStride" * j) = y.testBit j := by
  have hlt : v "posBase" + v "posStride" * j < v "ppBase" := by
    have := Nat.mul_lt_mul_of_pos_left hj h.stride_pos
    have := h.data_address
    have := h.address_product
    omega
  rw [label, clearBand_notMem _ _ _ (fun hm ↦ by have := (mem_stride1 _ _ _).mp hm; omega)]
  exact writeBits_stride_at _ _ _ h.stride_pos _ _ _ hj

theorem label_address (v : String → Nat) (h : Layout v) (z addr y j : Nat) (hj : j < v "a") :
    label v z addr y (v "addrBase" + j) = addr.testBit j := by
  have hlt : v "addrBase" + j < v "ppBase" := by have := h.address_product; omega
  rw [label, clearBand_notMem _ _ _ (fun hm ↦ by have := (mem_stride1 _ _ _).mp hm; omega),
    writeBits_stride_off _ _ _ _ _ _ (by
      intro i hi
      have := Nat.mul_lt_mul_of_pos_left hi h.stride_pos
      have := h.data_address
      omega)]
  simpa only [Nat.one_mul] using! writeBits_stride_at (v "addrBase") 1 addr (by omega)
    (v "a") (spect v z) j hj

theorem label_off (v : String → Nat) (z addr y q : Nat)
    (hpp : ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "a"))
    (hp : ∀ j < v "W", q ≠ v "posBase" + v "posStride" * j)
    (ha : ∀ j < v "a", q ≠ v "addrBase" + j) : label v z addr y q = spect v z q := by
  rw [label, clearBand_notMem _ _ _ (fun hm ↦ hpp ((mem_stride1 _ _ _).mp hm)),
    writeBits_stride_off _ _ _ _ _ _ hp,
    writeBits_stride_off _ _ _ _ _ _ (by simpa only [Nat.one_mul] using! ha)]

theorem labelIn_rec (v : String → Nat) (z addr y j : Nat) (hj : j < records v) :
    labelIn v z addr y (v "cb" + j) = false :=
  clearBand_mem _ _ _ ((mem_stride1 _ _ _).mpr ⟨by omega, by omega⟩)

theorem labelIn_off (v : String → Nat) (z addr y q : Nat)
    (hq : ¬ (v "cb" ≤ q ∧ q < recEnd v)) : labelIn v z addr y q = label v z addr y q :=
  clearBand_notMem _ _ _ (fun hm ↦ hq ((mem_stride1 _ _ _).mp hm))

theorem labelIn_pp (v : String → Nat) (h : Layout v) (z addr y S : Nat) (hS : S < 2 ^ v "a") :
    labelIn v z addr y (v "ppBase" + S) = false := by
  have := h.product_records
  have hre : recEnd v = v "cb" + records v := rfl
  rw [labelIn_off _ _ _ _ _ (by omega)]
  exact label_pp v z addr y S hS

theorem labelIn_position (v : String → Nat) (h : Layout v) (z addr y j : Nat)
    (hj : j < v "W") : labelIn v z addr y (v "posBase" + v "posStride" * j) = y.testBit j := by
  have := Nat.mul_lt_mul_of_pos_left hj h.stride_pos
  have := h.data_address
  have := h.address_product
  have := h.product_records
  have hpow := Nat.two_pow_pos (v "a")
  have hre : recEnd v = v "cb" + records v := rfl
  rw [labelIn_off _ _ _ _ _ (by omega)]
  exact label_position v h z addr y j hj

theorem labelIn_address (v : String → Nat) (h : Layout v) (z addr y j : Nat)
    (hj : j < v "a") : labelIn v z addr y (v "addrBase" + j) = addr.testBit j := by
  have := h.address_product
  have := h.product_records
  have hpow := Nat.two_pow_pos (v "a")
  have hre : recEnd v = v "cb" + records v := rfl
  rw [labelIn_off _ _ _ _ _ (by omega)]
  exact label_address v h z addr y j hj

/-- off the position and product bands the entry member and any exit member agree -/
theorem labelIn_eq_label (v : String → Nat) (h : Layout v) (z addr y y' q : Nat)
    (hq : q < v "ppBase" ∨ v "ppBase" + 2 ^ v "a" ≤ q)
    (hp : ∀ j < v "W", q ≠ v "posBase" + v "posStride" * j) :
    labelIn v z addr y q = label v z addr y' q := by
  have hpc := h.product_records
  have hpow := Nat.two_pow_pos (v "a")
  have hre : recEnd v = v "cb" + records v := rfl
  have hpp : ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "a") := by omega
  by_cases hrec : v "cb" ≤ q ∧ q < recEnd v
  · obtain ⟨j, rfl⟩ : ∃ j, q = v "cb" + j := ⟨q - v "cb", by omega⟩
    rw [labelIn_rec v z addr y j (by omega),
      label_off v z addr y' _ hpp hp (by intro i hi; have := h.address_product; omega)]
    exact (spect_rec v z _ hrec).symm
  · rw [labelIn_off _ _ _ _ _ hrec]
    by_cases ha : ∃ j < v "a", q = v "addrBase" + j
    · obtain ⟨j, hj, rfl⟩ := ha
      rw [label_address v h z addr y j hj, label_address v h z addr y' j hj]
    · have ha' : ∀ j < v "a", q ≠ v "addrBase" + j := fun j hj he ↦ ha ⟨j, hj, he⟩
      rw [label_off v z addr y q hpp hp ha', label_off v z addr y' q hpp hp ha']

/-! ### the bands and the values, read off the parse -/

theorem recEnd_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) :
    SExpr.evalF gDefs F c lpRecEnd = ((recEnd v : Nat) : ℂ) := by
  have vv (s : String) (hs : s ∈ names) := valN_var gDefs F c s (v s) (hv s hs)
  have vp := valN_pow gDefs F c (.lit 2) (.var "a") 2 (v "a")
    (evalF_lit_any _ _ _ _) (vv _ (by simp [names]))
  have hn : v "a" + 1 ≤ 2 ^ v "a" := Nat.lt_two_pow_self
  have vr := valN_sub gDefs F c _ _ _ 1
    (valN_sub gDefs F c _ _ _ (v "a") vp (vv _ (by simp [names])) (by omega))
    (evalF_lit_any _ _ _ _) (by omega)
  exact evalF_add_nat _ _ _ _ _ _ _ (vv _ (by simp [names])) vr

theorem band_values (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) :
    (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "a"))).wires gDefs F c =
      strideWires (v "addrBase") 1 (v "a") ∧
    FormalRV.Examples.Lookup.posBand.wires gDefs F c = strideWires (v "posBase") (v "posStride") (v "W") ∧
    (Band.range .q (.var "ppBase") (.add (.var "ppBase")
      (.pow (.lit 2) (.var "a")))).wires gDefs F c =
      strideWires (v "ppBase") 1 (2 ^ v "a") ∧
    lpRecordBand.wires gDefs F c = strideWires (v "cb") 1 (records v) ∧
    (Band.range .q (.lit 0) (.var "cb")).wires gDefs F c = strideWires 0 1 (v "cb") ∧
    (Band.range .q lpRecEnd (.var "dim")).wires gDefs F c =
      strideWires (recEnd v) 1 (v "dim" - recEnd v) := by
  have vv (s : String) (hs : s ∈ names) := valN_var gDefs F c s (v s) (hv s hs)
  have vp := valN_pow gDefs F c (.lit 2) (.var "a") 2 (v "a")
    (evalF_lit_any _ _ _ _) (vv _ (by simp [names]))
  have vr := recEnd_value F c v hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel_left] using! wires_range_q gDefs F c _ _
      (v "addrBase") (v "addrBase" + v "a") (vv _ (by simp [names]))
      (evalF_add_nat _ _ _ _ _ _ _ (vv _ (by simp [names])) (vv _ (by simp [names])))
  · rw [FormalRV.Examples.Lookup.posBand, wires_strided_q gDefs F c _ _ _ (v "posBase")
      (v "posBase" + v "posStride" * v "W") (v "posStride") (vv _ (by simp [names]))
      (evalF_add_nat _ _ _ _ _ _ _ (vv _ (by simp [names]))
        (evalF_mul_nat _ _ _ _ _ _ _ (vv _ (by simp [names])) (vv _ (by simp [names]))))
      (vv _ (by simp [names])) h.stride_pos, Nat.add_sub_cancel_left,
      stride_cells _ _ h.stride_pos]
  · simpa only [Nat.add_sub_cancel_left] using! wires_range_q gDefs F c _ _
      (v "ppBase") (v "ppBase" + 2 ^ v "a") (vv _ (by simp [names]))
      (evalF_add_nat _ _ _ _ _ _ _ (vv _ (by simp [names])) vp)
  · simpa only [lpRecordBand, Nat.add_sub_cancel_left] using! wires_range_q gDefs F c
      (.var "cb") lpRecEnd (v "cb") (recEnd v) (vv _ (by simp [names])) vr
  · simpa only [Nat.sub_zero] using! wires_range_q gDefs F c (.lit 0) (.var "cb") 0 (v "cb")
      (evalF_lit_any _ _ _ _) (vv _ (by simp [names]))
  · exact wires_range_q gDefs F c lpRecEnd (.var "dim") (recEnd v) (v "dim") vr
      (vv _ (by simp [names]))

theorem writers_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (z addr y out : Nat)
    (hz : c.lookupVar "z" = (z : ℂ))
    (ha : c.lookupVar "addr" = (addr : ℂ)) (hy : c.lookupVar "y" = (y : ℂ))
    (ho : SExpr.evalF gDefs F c lpOutE = (out : ℂ)) :
    basisOf gDefs F c lpInput (fun _ ↦ false) = labelIn v z addr y ∧
      basisOf gDefs F c lpPost (fun _ ↦ false) = label v z addr out := by
  obtain ⟨hA, hP, hZ, hR, hLo, hHi⟩ := band_values F c v hv h
  have hsh := valN_shr gDefs F c (.var "z") lpRecEnd z (recEnd v) (valN_var _ _ _ _ _ hz)
    (recEnd_value F c v hv)
  have hs : basisOf gDefs F c lpSpect (fun _ ↦ false) = spect v z := by
    simp only [lpSpect, lpSpectLo, lpSpectHi, basisOf, hLo, hHi, evalF_var_any, hz,
      toN_natCast, valN_toN hsh, spect, Nat.shiftRight_eq_div_pow]
  have hb (X : SExpr) (x : Nat) (hx : SExpr.evalF gDefs F c X = (x : ℂ)) :
      basisOf gDefs F c (((lpSpect.tensor lpAddrW).tensor (.ketE X FormalRV.Examples.Lookup.posBand)).tensor lpPPW)
        (fun _ ↦ false) = label v z addr x := by
    simp only [basisOf, lpAddrW, lpPPW, hA, hP, hZ, evalF_var_any, ha, toN_natCast, hx, hs,
      label, clearBand]
  constructor
  · change basisOf _ _ _ (.ketConst false lpRecordBand)
      (basisOf _ _ _ (((lpSpect.tensor lpAddrW).tensor (.ketE (.var "y") FormalRV.Examples.Lookup.posBand)).tensor
        lpPPW) _) = _
    rw [hb _ y (valN_var _ _ _ _ _ hy)]
    simp only [basisOf, hR, labelIn, clearBand]
  · exact hb _ out ho

theorem output_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ))
    (addr y : Nat) (ha : c.lookupVar "addr" = (addr : ℂ))
    (hy : c.lookupVar "y" = (y : ℂ)) :
    SExpr.evalF gDefs (fuel F v) c lpOutE =
      (xorNN (v "W") y (anfFoldN tanf (v "a") (v "W") (v "tOff") addr (2 ^ v "a")) : ℂ) := by
  have vv (f : Nat) (s : String) (hs : s ∈ names) := valN_var gDefs f c s (v s) (hv s hs)
  have hl := lookupVal_value_at tanf (v "a") (v "W") (v "tOff") addr (F + v "W") c ht
    _ _ _ _ (fun f ↦ vv f _ (by simp [names])) (fun f ↦ vv f _ (by simp [names]))
    (fun f ↦ vv f _ (by simp [names])) (fun f ↦ valN_var _ _ _ _ _ ha)
  have hl' : SExpr.evalF gDefs
      (F + anfFuel (v "a") (v "W") (2 ^ v "a") + 2 + v "W") c
      (.app "lookupVal" [.var "a", .var "W", .var "tOff", .var "addr"]) =
      (anfFoldN tanf (v "a") (v "W") (v "tOff") addr (2 ^ v "a") : ℂ) := by
    rw [show F + v "W" + anfFuel (v "a") (v "W") (2 ^ v "a") + 2 =
      F + anfFuel (v "a") (v "W") (2 ^ v "a") + 2 + v "W" by omega] at hl
    exact hl
  exact bitXor_value_at y _ (v "W")
    (F + anfFuel (v "a") (v "W") (2 ^ v "a") + 2) c _ _ _
    (vv _ _ (by simp [names])) (valN_var _ _ _ _ _ hy) hl'

/-- the lookup takes the entry member to the exit member at the looked-up word -/
theorem label_action (v : String → Nat) (h : Layout v) (tanf : Nat → Nat) (z addr y : Nat) :
    lookupPPAct (v "a") (v "W") (v "addrBase") (v "ppBase") (v "posBase")
      (v "posStride") (v "tOff") tanf (labelIn v z addr y) =
    label v z addr (xorNN (v "W") y
      (anfFoldN tanf (v "a") (v "W") (v "tOff") addr (2 ^ v "a"))) := by
  obtain ⟨_, hz, hy⟩ := lookupPPAct_bands (v "a") (v "W") (v "addrBase") (v "ppBase")
    (v "posBase") (v "posStride") (v "tOff") addr tanf (labelIn v z addr y) h.address_pos
    h.stride_pos h.data_address h.address_product
    (fun j hj ↦ labelIn_pp v h z addr y j hj) (labelIn_address v h z addr y)
  funext q
  by_cases hp : ∃ j < v "W", q = v "posBase" + v "posStride" * j
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [hy j hj, labelIn_position v h z addr y j hj, label_position v h z addr _ j hj,
      testBit_xorNN _ _ _ _ hj]
  · have hpo : ∀ j < v "W", q ≠ v "posBase" + v "posStride" * j := by
      intro j hj he; exact hp ⟨j, hj, he⟩
    by_cases hq : q < v "ppBase" ∨ v "ppBase" + 2 ^ v "a" ≤ q
    · rw [HoareLookupCoherent.lookup_action_off _ _ _ _ _ _ _ _ tanf h.address_pos
        h.stride_pos h.data_address h.address_product hq hpo]
      exact labelIn_eq_label v h z addr y _ q hq hpo
    · have hhi : q - v "ppBase" < 2 ^ v "a" := by omega
      have hq' : q = v "ppBase" + (q - v "ppBase") := by omega
      rw [hq', hz _ hhi, label_pp v z addr _ _ hhi]

/-! ### the family as a finite superposition -/

abbrev Index := Nat × Nat × Nat

def context (c : Ctx) (p : Index) : Ctx :=
  ((c.withVar "z" (p.1 : ℂ)).withVar "addr" (p.2.1 : ℂ)).withVar "y" (p.2.2 : ℂ)
def indices (v : String → Nat) : Finset Index :=
  Finset.range (2 ^ v "dim") ×ˢ (Finset.range (2 ^ v "a") ×ˢ Finset.range (2 ^ v "W"))
def encode (v : String → Nat) (p : Index) : Nat :=
  p.1 + 2 ^ v "dim" * (p.2.1 + 2 ^ v "a" * p.2.2)
noncomputable def amplitude (c : Ctx) (v : String → Nat) (p : Index) : ℂ :=
  c.lookupAmp "α" (encode v p)

theorem mem_indices (v : String → Nat) (p : Index) :
    p ∈ indices v ↔ p.1 < 2 ^ v "dim" ∧ p.2.1 < 2 ^ v "a" ∧ p.2.2 < 2 ^ v "W" := by
  simp [indices, Finset.mem_product]

theorem encode_injective (v : String → Nat) (p q : Index) (hp : p ∈ indices v)
    (hq : q ∈ indices v) (h : encode v p = encode v q) : p = q := by
  rw [mem_indices] at hp hq
  have h1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ v "dim") h
    simpa [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1]
      using! this
  have h2 : p.2.1 + 2 ^ v "a" * p.2.2 = q.2.1 + 2 ^ v "a" * q.2.2 := by
    have := congrArg (· / 2 ^ v "dim") h
    simpa [encode, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp.1,
      Nat.div_eq_of_lt hq.1] using! this
  have h21 : p.2.1 = q.2.1 := by
    have := congrArg (· % 2 ^ v "a") h2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hq.2.1]
      using! this
  have h22 : p.2.2 = q.2.2 := by
    have := congrArg (· / 2 ^ v "a") h2
    simpa [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp.2.1,
      Nat.div_eq_of_lt hq.2.1] using! this
  exact Prod.ext h1 (Prod.ext h21 h22)

theorem family_vector (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F c (v "dim") (lpFamily w) =
      ∑ p ∈ indices v, amplitude c v p •
        f_to_vec (v "dim") (basisOf gDefs F (context c p) w (fun _ ↦ false)) := by
  rw [lpFamily, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hv _ (by simp [names]))))]
  simp only [indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have ha : (c.withVar "z" (z : ℂ)).lookupVar "a" = (v "a" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "a" (by simp [names])
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "a") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ ha))]
  apply Finset.sum_congr rfl
  intro a _
  have hW : ((c.withVar "z" (z : ℂ)).withVar "addr" (a : ℂ)).lookupVar "W" = (v "W" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "W" (by simp [names])
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "W") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hW))]
  apply Finset.sum_congr rfl
  intro y _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  congr 1
  have hv' := hv.bind z a y
  have hindex : SExpr.evalF gDefs F (((c.withVar "z" (z : ℂ)).withVar "addr" (a : ℂ)).withVar
      "y" (y : ℂ)) lpAmpIdx = ((z + 2 ^ v "dim" * (a + 2 ^ v "a" * y) : Nat) : ℂ) := by
    apply evalF_add_nat
    · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _)
          (valN_var _ _ _ _ _ (hv' _ (by simp [names])))
      · apply evalF_add_nat
        · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
        · apply evalF_mul_nat
          · exact valN_pow _ _ _ _ _ 2 (v "a") (evalF_lit_any _ _ _ _)
              (valN_var _ _ _ _ _ (hv' _ (by simp [names])))
          · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  rw [SExpr.evalF, hindex, toN_natCast]
  rfl

theorem family_density (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefs F c (v "dim") { ket := lpFamily w } =
      superOf (v "dim") (indices v) (amplitude c v)
        (fun p ↦ basisOf gDefs F (context c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c v hv w hw]
  exact (superOf_eq_ket _ _ _ _).symm

/-- the two members at a family index, read off the parse -/
theorem members_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ))
    (p : Index) :
    basisOf gDefs (fuel F v) (context c p) lpInput (fun _ ↦ false) =
        labelIn v p.1 p.2.1 p.2.2 ∧
      basisOf gDefs (fuel F v) (context c p) lpPost (fun _ ↦ false) =
        label v p.1 p.2.1 (xorNN (v "W") p.2.2
          (anfFoldN tanf (v "a") (v "W") (v "tOff") p.2.1 (2 ^ v "a"))) := by
  have hv' := hv.bind p.1 p.2.1 p.2.2
  have hz : (context c p).lookupVar "z" = (p.1 : ℂ) := by
    simp [context, Ctx.withVar, Ctx.lookupVar]
  have ha : (context c p).lookupVar "addr" = (p.2.1 : ℂ) := by
    simp [context, Ctx.withVar, Ctx.lookupVar]
  have hy : (context c p).lookupVar "y" = (p.2.2 : ℂ) := by
    simp [context, Ctx.withVar, Ctx.lookupVar]
  exact writers_value (fuel F v) _ v hv' h p.1 p.2.1 p.2.2 _ hz ha hy
    (output_value F _ v hv' tanf ht p.2.1 p.2.2 ha hy)

#verify_clean label_action
#verify_clean family_density
#verify_clean layout_of_requires
#verify_clean requires_of_layout
#verify_clean writers_value
#verify_clean output_value
#verify_clean members_value

end FormalRV.Audit.Gidney2025.HoareLookupWriters
