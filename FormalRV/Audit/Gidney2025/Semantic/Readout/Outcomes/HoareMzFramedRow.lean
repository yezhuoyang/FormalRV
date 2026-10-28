import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutCore
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeContract
import FormalRV.QParamSpec.Hoare.Basis.BasisToCoherent
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport

/-!
# The spectator-framed `mzDescending` row

This module proves the spectator-framed `mzDescending` row: the same circuit, with the rest of the machine
carried coherently (`Σ z < 2^dim . α(z) * |z⟩_q[0, dim) ⊗ …`), the measured rail `|x⟩` reset to `|0⟩` and
the records `|x⟩_q[cb, cb + W)` named. `block` proves the row from the gadget's own lowered body (`mzChain`,
a fold of measure/record and reset cells). `row_cells`, `row_frame`, `row_lists`, `chain_frame` and
`chain_lists` are the caller's readings: they use the parsed row only, the caller's retained cells being
carried by the row's spectator family. The last section adds the row's Born column
(`HoareReadoutContracts.mz_semantic`) and binds every source binder row to the parsed gadget call
(`mz_parsed_contract`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareMzFramedRow

open scoped BigOperators Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open HoareReadoutContracts (Geometry dataCells names)
open MzOutcomes (mzChain mzCell mzFold mzAct mzFold_succ mzFold_slot_above
  mzFold_wire_above mzFold_slot)

qparmspec_def mzRow from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "mzDescending"

/-! ### The parsed row -/

def spectBand : Band := .range .q (.lit 0) (.var "dim")
def recBand : Band := .range .q (.var "cb") ((SExpr.var "cb").add (.var "W"))
def railBand : Band := .strided .q (.var "base")
  ((SExpr.var "base").add ((SExpr.var "stride").mul (.var "W"))) (.var "stride")
def inW : Writer :=
  ((Writer.ketE (.var "z") spectBand).tensor (.ketConst false recBand)).tensor
    (.ketE (.var "x") railBand)
def outW : Writer :=
  ((Writer.ketE (.var "z") spectBand).tensor (.ketE (.var "x") recBand)).tensor
    (.ketConst false railBand)
def fam (w : Writer) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (.smul (.amp "α" (.var "z")) (.w w))

theorem row_binders :
    mzRow.binders = [("x", some ((SExpr.lit 2).pow (.var "W"))), ("α", none)] := rfl
theorem row_assumes : mzRow.assumes = some { ket := fam inW } := rfl
theorem row_ensures : mzRow.ensures = some { ket := fam outW } := rfl
theorem row_requires : mzRow.requires = SemanticProof.gMzDescendingReq.requires := rfl
theorem row_outcomes : mzRow.outcomes = SemanticProof.gMzDescendingReq.outcomes := rfl
theorem row_is_parsed : mzRow = SemanticProof.gMzDescendingReq := rfl

/-! ### Parameter values and the geometry the `requires` states -/

def Values (c : Ctx) (v : String → Nat) : Prop :=
  ∀ name ∈ names, c.lookupVar name = (v name : ℂ)

theorem Values.bind {c : Ctx} {v : String → Nat} (h : Values c v) (name : String)
    (hn : name ∉ names) (z : ℂ) : Values (c.withVar name z) v := by
  intro x hx
  rw [lookupVar_withVar_ne' _ _ _ _ (by intro he; subst x; exact hn hx)]
  exact h x hx

theorem Values.amp {c : Ctx} {v : String → Nat} (h : Values c v) (a : String)
    (g : Nat → ℂ) : Values { c with amps := (a, g) :: c.amps } v := h

theorem geometry_of_requires (de : DefEnv) (F : Nat) (v : String → Nat) (c : Ctx)
    (hc : Values c v) (hr : SProp'.holds de F c mzRow.requires) : Geometry v := by
  rw [row_requires, SemanticProof.mz_requires_is_the_parse] at hr
  obtain ⟨hst, hdata, hrec, hsep⟩ := hr
  have hv (s : String) (hs : s ∈ names) := valN_var de F c s _ (hc s hs)
  refine ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hv _ (by simp [names])) hst,
    ?_, le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])))
      (hv _ (by simp [names])) hrec, ?_⟩
  · intro k hk
    have hck := hc.bind "k" (by simp [names]) (k : ℂ)
    exact lt_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hck _ (by simp [names])))
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hck _ (by simp [names])))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (valN_var _ _ _ _ _ (hck _ (by simp [names])))
      (hdata k (by rwa [valN_toN (hv _ (by simp [names]))]))
  · intro i j hi hj
    have hci := hc.bind "i" (by simp [names]) (i : ℂ)
    have hcij := hci.bind "j" (by simp [names]) (j : ℂ)
    have hij := hsep i (by rwa [valN_toN (hv _ (by simp [names]))]) j
      (by rwa [valN_toN (valN_var _ _ _ _ _ (hci _ (by simp [names])))])
    exact ne_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij _ (by simp [names])))
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij _ (by simp [names])))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij _ (by simp [names])))
        (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))) hij

theorem requires_of_geometry (de : DefEnv) (F : Nat) (v : String → Nat) (c : Ctx)
    (hc : Values c v) (hg : Geometry v) : SProp'.holds de F c mzRow.requires := by
  rw [row_requires, SemanticProof.mz_requires_is_the_parse]
  have hv (s : String) (hs : s ∈ names) := valN_var de F c s _ (hc s hs)
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hv _ (by simp [names]))
    hg.stride_pos, ?_, holds_le _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names])))
      (hv _ (by simp [names])) hg.record_fit, ?_⟩
  · intro k hk
    rw [valN_toN (hv _ (by simp [names]))] at hk
    have hck := hc.bind "k" (by simp [names]) (k : ℂ)
    exact holds_lt _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hck _ (by simp [names])))
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hck _ (by simp [names])))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (valN_var _ _ _ _ _ (hck _ (by simp [names]))) (hg.data_fit k hk)
  · intro i hi j hj
    rw [valN_toN (hv _ (by simp [names]))] at hi
    have hci := hc.bind "i" (by simp [names]) (i : ℂ)
    have hcij := hci.bind "j" (by simp [names]) (j : ℂ)
    rw [valN_toN (valN_var _ _ _ _ _ (hci _ (by simp [names])))] at hj
    exact holds_ne _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij _ (by simp [names])))
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij _ (by simp [names])))
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))))
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hcij _ (by simp [names])))
        (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))) (hg.separated i j hi hj)

/-! ### Family members -/

noncomputable def clear (ws : List Nat) (f : BasisFn) : BasisFn :=
  ws.foldl (fun g w ↦ setAt g w false) f

noncomputable def spect (v : String → Nat) (z : Nat) : BasisFn :=
  writeBits (List.range (v "dim")) z (fun _ ↦ false)

noncomputable def lin (v : String → Nat) (x z : Nat) : BasisFn :=
  writeBits (strideWires (v "base") (v "stride") (v "W")) x
    (clear (strideWires (v "cb") 1 (v "W")) (spect v z))

noncomputable def lout (v : String → Nat) (x z : Nat) : BasisFn :=
  clear (strideWires (v "base") (v "stride") (v "W"))
    (writeBits (strideWires (v "cb") 1 (v "W")) x (spect v z))

theorem rail_mem (v : String → Nat) (q : Nat) :
    q ∈ strideWires (v "base") (v "stride") (v "W") ↔
      ∃ k < v "W", q = v "base" + v "stride" * k := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

theorem rec_mem (v : String → Nat) (q : Nat) :
    q ∈ strideWires (v "cb") 1 (v "W") ↔ ∃ k < v "W", q = v "cb" + k := by
  simp only [strideWires, List.mem_map, List.mem_range, Nat.one_mul]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

theorem lin_rail (v : String → Nat) (hg : Geometry v) (x z k : Nat) (hk : k < v "W") :
    lin v x z (v "base" + v "stride" * k) = x.testBit k :=
  writeBits_stride_at _ _ _ hg.stride_pos _ _ _ hk

theorem lin_rec (v : String → Nat) (hg : Geometry v) (x z k : Nat) (hk : k < v "W") :
    lin v x z (v "cb" + k) = false := by
  rw [lin, writeBits_stride_off _ _ _ _ _ _
    (fun i hi he ↦ hg.separated i k hi hk he.symm)]
  exact foldl_setAtBit_mem false _ _ _ ((rec_mem v _).mpr ⟨k, hk, rfl⟩)

theorem lin_off (v : String → Nat) (x z q : Nat)
    (hq : ∀ k < v "W", q ≠ v "base" + v "stride" * k ∧ q ≠ v "cb" + k) :
    lin v x z q = spect v z q := by
  rw [lin, writeBits_stride_off _ _ _ _ _ _ (fun k hk ↦ (hq k hk).1)]
  apply foldl_setAtBit_notMem
  intro hm
  obtain ⟨k, hk, he⟩ := (rec_mem v q).mp hm
  exact (hq k hk).2 he

theorem lout_rail (v : String → Nat) (x z k : Nat) (hk : k < v "W") :
    lout v x z (v "base" + v "stride" * k) = false :=
  foldl_setAtBit_mem false _ _ _ ((rail_mem v _).mpr ⟨k, hk, rfl⟩)

theorem lout_rec (v : String → Nat) (hg : Geometry v) (x z k : Nat) (hk : k < v "W") :
    lout v x z (v "cb" + k) = x.testBit k := by
  unfold lout clear
  rw [foldl_setAtBit_notMem]
  · simpa only [Nat.one_mul] using
      writeBits_stride_at (v "cb") 1 x Nat.one_pos (v "W") (spect v z) k hk
  · intro hm
    obtain ⟨i, hi, he⟩ := (rail_mem v _).mp hm
    exact hg.separated i k hi hk he.symm

theorem lout_off (v : String → Nat) (x z q : Nat)
    (hq : ∀ k < v "W", q ≠ v "base" + v "stride" * k ∧ q ≠ v "cb" + k) :
    lout v x z q = spect v z q := by
  unfold lout clear
  rw [foldl_setAtBit_notMem]
  · apply writeBits_stride_off
    intro k hk
    simpa only [Nat.one_mul] using (hq k hk).2
  · intro hm
    obtain ⟨k, hk, he⟩ := (rail_mem v q).mp hm
    exact (hq k hk).1 he

theorem spect_at (v : String → Nat) (z q : Nat) (hq : q < v "dim") :
    spect v z q = z.testBit q := by
  rw [spect, writeBits_range, if_pos hq]

/-! ### The parsed families as finite superpositions -/

theorem band_values (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) :
    Band.wires de F c spectBand = List.range (v "dim") ∧
    Band.wires de F c recBand = strideWires (v "cb") 1 (v "W") ∧
    Band.wires de F c railBand = strideWires (v "base") (v "stride") (v "W") := by
  have hv (s : String) (hs : s ∈ names) := valN_var de F c s _ (hc s hs)
  refine ⟨?_, ?_, ?_⟩
  · rw [spectBand, wires_range_q _ _ _ _ _ 0 (v "dim") (evalF_lit_any _ _ _ _)
      (hv _ (by simp [names])), Nat.sub_zero, strideWires_zero_one]
  · rw [recBand, wires_range_q _ _ _ _ _ (v "cb") (v "cb" + v "W")
      (hv _ (by simp [names]))
      (evalF_add_nat _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names]))),
      Nat.add_sub_cancel_left]
  · rw [railBand, wires_strided_q _ _ _ _ _ _ (v "base")
      (v "base" + v "stride" * v "W") (v "stride")
      (hv _ (by simp [names]))
      (evalF_add_nat _ _ _ _ _ _ _ (hv _ (by simp [names]))
        (evalF_mul_nat _ _ _ _ _ _ _ (hv _ (by simp [names])) (hv _ (by simp [names]))))
      (hv _ (by simp [names])) hg.stride_pos,
      Nat.add_sub_cancel_left, stride_cells _ _ hg.stride_pos]

/-- the member context `z` of a row context with `x` bound -/
theorem member_values (c : Ctx) (v : String → Nat) (hc : Values c v) (z : Nat) :
    Values (c.withVar "z" (z : ℂ)) v := hc.bind "z" (by simp [names]) _

theorem basis_in (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) (x : Nat) (hx : c.lookupVar "x" = (x : ℂ)) (z : Nat) :
    basisOf de F (c.withVar "z" (z : ℂ)) inW (fun _ ↦ false) = lin v x z := by
  have hb := band_values de F _ v (member_values c v hc z) hg
  have hzv : toN (SExpr.evalF de F (c.withVar "z" (z : ℂ)) (.var "z")) = z :=
    valN_toN (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
  have hxv : toN (SExpr.evalF de F (c.withVar "z" (z : ℂ)) (.var "x")) = x :=
    valN_toN (valN_var _ _ _ _ _ (by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hx))
  simp only [inW, basisOf, hb.1, hb.2.1, hb.2.2, hzv, hxv]
  rfl

theorem basis_out (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) (x : Nat) (hx : c.lookupVar "x" = (x : ℂ)) (z : Nat) :
    basisOf de F (c.withVar "z" (z : ℂ)) outW (fun _ ↦ false) = lout v x z := by
  have hb := band_values de F _ v (member_values c v hc z) hg
  have hzv : toN (SExpr.evalF de F (c.withVar "z" (z : ℂ)) (.var "z")) = z :=
    valN_toN (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
  have hxv : toN (SExpr.evalF de F (c.withVar "z" (z : ℂ)) (.var "x")) = x :=
    valN_toN (valN_var _ _ _ _ _ (by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hx))
  simp only [outW, basisOf, hb.1, hb.2.1, hb.2.2, hzv, hxv]
  rfl

theorem fam_vector (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (w : Writer) (hw : isBasisWriter w = true) (lab : Nat → BasisFn)
    (hl : ∀ z : Nat, basisOf de F (c.withVar "z" (z : ℂ)) w (fun _ ↦ false) = lab z) :
    Ket.toVec de F c (v "dim") (fam w) =
      ∑ z ∈ Finset.range (2 ^ v "dim"), c.lookupAmp "α" z • f_to_vec (v "dim") (lab z) := by
  rw [fam, toVec_sum_amp _ _ _ _ _ _ _ _ hw,
    valN_toN (valN_pow de F c _ _ 2 (v "dim") (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hc _ (by simp [names])))), ← finset_range_sum_eq_list]
  exact Finset.sum_congr rfl (fun z _ ↦ by simp only [hl])

theorem fam_mem (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) (w1 w2 : Writer) (q : Nat) (hq : q < v "dim") :
    q ∈ Ket.wires de F c (fam (((Writer.ketE (.var "z") spectBand).tensor w1).tensor w2)) := by
  simp only [fam, Ket.wires, List.mem_flatMap, Writer.wires, List.mem_append]
  refine ⟨0, ?_, ?_⟩
  · simp only [valN_toN (valN_pow de F c _ _ 2 (v "dim") (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hc _ (by simp [names])))), List.bind_eq_flatMap, List.pure_def,
      List.mem_flatMap, List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · left; left
    rw [(band_values de F _ v (hc.bind "z" (by simp [names]) 0) hg).1]
    exact List.mem_range.mpr hq

theorem fam_names_all (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) (w1 w2 : Writer) :
    restWires (v "dim") (Ket.wires de F c
      (fam (((Writer.ketE (.var "z") spectBand).tensor w1).tensor w2))) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  rw [List.mem_range] at hq
  simp only [decide_eq_true_eq, not_not]
  exact fam_mem de F c v hc hg w1 w2 q hq

/-! ### The body's action on the family (the gadget's own proof) -/

theorem mzFold_wire_zero (base stride cb N : Nat) (hst : 0 < stride)
    (hsep : ∀ a b : Nat, a < N → b < N → base + stride * a ≠ cb + b) :
    ∀ W, W ≤ N → ∀ (f : BasisFn) (i : Nat), i < W →
      mzFold base stride cb W f (base + stride * i) = false := by
  intro W
  induction W with
  | zero => intro _ _ i hi; omega
  | succ M ih =>
    intro hM f i hi
    rw [mzFold_succ]
    show update (update _ (cb + M) _) (base + stride * M) false (base + stride * i) = false
    by_cases hiM : i = M
    · subst hiM; exact update_eq _ _ _
    · have hne : base + stride * i ≠ base + stride * M := by
        intro he
        exact hiM (Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel he))
      rw [update_neq _ _ _ _ hne,
        update_neq _ _ _ _ (fun he ↦ hsep i M (by omega) (by omega) he)]
      exact ih (by omega) f i (by omega)

theorem mzFold_off (base stride cb : Nat) :
    ∀ W (f : BasisFn) (q : Nat), (∀ k < W, q ≠ base + stride * k ∧ q ≠ cb + k) →
      mzFold base stride cb W f q = f q := by
  intro W
  induction W with
  | zero => intro f q _; rfl
  | succ M ih =>
    intro f q hq
    rw [mzFold_succ]
    show update (update _ (cb + M) _) (base + stride * M) false q = _
    rw [update_neq _ _ _ _ (hq M (by omega)).1, update_neq _ _ _ _ (hq M (by omega)).2]
    exact ih f q (fun k hk ↦ hq k (by omega))

/-- The lowered sweep on every basis pair with clean records and equal rails. -/
theorem chain_pair (dim base stride cb N : Nat) (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < N → base + stride * k < dim) (hcd : cb + N ≤ dim)
    (hsep : ∀ a b : Nat, a < N → b < N → base + stride * a ≠ cb + b) :
    ∀ W, W ≤ N → ∀ f g : BasisFn, (∀ i < N, f (cb + i) = false) →
      (∀ i < N, g (cb + i) = false) →
      (∀ i < N, f (base + stride * i) = g (base + stride * i)) →
      c_eval (mzChain dim base stride cb W) (outerOf dim f g) =
        outerOf dim (mzFold base stride cb W f) (mzFold base stride cb W g) := by
  intro W
  induction W with
  | zero => intro _ f g _ _ _; rfl
  | succ M ih =>
    intro hM f g hf hg hfg
    show c_eval (mzCell dim base stride cb M)
      (c_eval (mzChain dim base stride cb M) (outerOf dim f g)) = _
    rw [ih (by omega) f g hf hg hfg, mzFold_succ, mzFold_succ]
    have hF := mzFold_slot_above base stride cb N hsep M (by omega) f M le_rfl (by omega)
    have hG := mzFold_slot_above base stride cb N hsep M (by omega) g M le_rfl (by omega)
    have hwF := mzFold_wire_above base stride cb N hst hsep M (by omega) f M le_rfl (by omega)
    have hwG := mzFold_wire_above base stride cb N hst hsep M (by omega) g M le_rfl (by omega)
    rw [MzOutcomes.mzCell, FormalRV.QParamSpec.Hoare.mzInto_pair_channel dim _ _
      (hwd M (by omega)) (by omega) (fun he ↦ hsep M M (by omega) (by omega) he)
      _ _ (by rw [hF]; exact hf M (by omega)) (by rw [hG]; exact hg M (by omega)),
      if_pos (by rw [hwF, hwG]; exact hfg M (by omega)), one_smul]
    rfl

theorem fold_lin (v : String → Nat) (hg : Geometry v) (x z : Nat) :
    mzFold (v "base") (v "stride") (v "cb") (v "W") (lin v x z) = lout v x z := by
  funext q
  by_cases hr : ∃ k < v "W", q = v "cb" + k
  · obtain ⟨k, hk, rfl⟩ := hr
    rw [mzFold_slot _ _ _ (v "W") hg.stride_pos hg.separated (v "W") le_rfl _ k hk,
      lin_rail v hg x z k hk, lout_rec v hg x z k hk]
  · by_cases hd : ∃ k < v "W", q = v "base" + v "stride" * k
    · obtain ⟨k, hk, rfl⟩ := hd
      rw [mzFold_wire_zero _ _ _ (v "W") hg.stride_pos hg.separated (v "W") le_rfl _ k hk,
        lout_rail v x z k hk]
    · have hq : ∀ k < v "W", q ≠ v "base" + v "stride" * k ∧ q ≠ v "cb" + k :=
        fun k hk ↦ ⟨fun he ↦ hd ⟨k, hk, he⟩, fun he ↦ hr ⟨k, hk, he⟩⟩
      rw [mzFold_off _ _ _ _ _ _ hq, lin_off v x z q hq, lout_off v x z q hq]

theorem chain_family (v : String → Nat) (hg : Geometry v) (x : Nat) (a : Nat → ℂ) :
    c_eval (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
      (superOf (v "dim") (Finset.range (2 ^ v "dim")) a (lin v x)) =
      superOf (v "dim") (Finset.range (2 ^ v "dim")) a (lout v x) := by
  rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_map _ _ _ _ _
    (mzFold (v "base") (v "stride") (v "cb") (v "W"))]
  · exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun z _ ↦ fold_lin v hg x z)
  · intro z _ z' _
    exact chain_pair (v "dim") (v "base") (v "stride") (v "cb") (v "W") hg.stride_pos
      hg.data_fit hg.record_fit hg.separated (v "W") le_rfl _ _
      (fun i hi ↦ lin_rec v hg x z i hi) (fun i hi ↦ lin_rec v hg x z' i hi)
      (fun i hi ↦ by rw [lin_rail v hg x z i hi, lin_rail v hg x z' i hi])

theorem names_in (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) : restWires (v "dim") (Ket.wires de F c (fam inW)) = [] :=
  fam_names_all de F c v hc hg _ _

theorem names_out (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (hg : Geometry v) : restWires (v "dim") (Ket.wires de F c (fam outW)) = [] :=
  fam_names_all de F c v hc hg _ _

/-- The family density of a row context. -/
theorem fam_density (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (w : Writer) (hw : isBasisWriter w = true) (lab : Nat → BasisFn)
    (hl : ∀ z : Nat, basisOf de F (c.withVar "z" (z : ℂ)) w (fun _ ↦ false) = lab z) :
    Ket.toVec de F c (v "dim") (fam w) * (Ket.toVec de F c (v "dim") (fam w))ᴴ =
      superOf (v "dim") (Finset.range (2 ^ v "dim")) (fun z ↦ c.lookupAmp "α" z) lab := by
  rw [fam_vector de F c v hc w hw lab hl]
  exact (superOf_eq_ket _ _ _ _).symm

/-- A state meeting the row's `assumes` at a row context is the family's density. -/
theorem input_density (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hg : Geometry v) (x : Nat) (hx : c.lookupVar "x" = (x : ℂ)) (ρ : DensityMat (v "dim"))
    (hρ : AssertionHolds de F c (v "dim") mzRow.assumes ρ) :
    ρ = superOf (v "dim") (Finset.range (2 ^ v "dim")) (fun z ↦ c.lookupAmp "α" z)
      (lin v x) := by
  change satisfiesKetStab de F c (v "dim") (fam inW) ρ at hρ
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (names_in de F c v hv hg)] at hρ
  rw [hρ, fam_density de F c v hv inW rfl (lin v x) (basis_in de F c v hv hg x hx)]

/-- The row at one row context: `x` bound to any word, `α` the context's own table. -/
theorem blockAt (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hg : Geometry v) (x : Nat) (hx : c.lookupVar "x" = (x : ℂ)) :
    BlockAt mzRow de F c (v "dim")
      (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) := by
  intro ρ hρ
  have hin := input_density de F c v hv hg x hx ρ hρ
  change satisfiesKetStab de F c (v "dim") (fam outW) (c_eval _ ρ)
  apply satisfiesKetStab_of_eq
  rw [hin, fam_density de F c v hv outW rfl (lout v x) (basis_out de F c v hv hg x hx)]
  exact chain_family v hg x _

/-- The approved spectator-framed `mzDescending` row, from the gadget's own lowered body,
at every measured value `x < 2^W` and every amplitude table. -/
theorem block (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) :
    Block mzRow de F c (v "dim")
      (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) := by
  unfold Block
  rw [row_binders]
  intro x _ g hr
  let cc : Ctx := { c.withVar "x" (x : ℂ) with amps := ("α", g) :: c.amps }
  have hcc : Values cc v := hv.bind "x" (by simp [names]) _
  have hxv : cc.lookupVar "x" = (x : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  exact blockAt de F cc v hcc (geometry_of_requires de F v cc hcc hr) x hxv

/-! ### The caller's reading: the parsed row alone -/

def recordCells (v : String → Nat) (x : Nat) : List (Nat × Bool) :=
  (List.range (v "W")).map (fun k ↦ (v "cb" + k, x.testBit k))

def dirac (z0 : Nat) : Nat → ℂ := fun z ↦ if z = z0 then 1 else 0

theorem dirac_sum (dim z0 : Nat) (hz : z0 < 2 ^ dim) (G : Nat → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (∑ z ∈ Finset.range (2 ^ dim), dirac z0 z • G z) = G z0 := by
  rw [Finset.sum_eq_single z0]
  · simp [dirac]
  · intro z _ hne; simp [dirac, hne]
  · intro h; exact absurd (Finset.mem_range.mpr hz) h

/-- Consume the parsed row at the input's own Dirac amplitude: the rail is reset, the records
carry the measured word, and every other cell is retained. -/
theorem row_cells (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hg : Geometry v) (C : BaseCom (v "dim"))
    (rows : Block mzRow de F c (v "dim") C) (x : Nat) (hx : x < 2 ^ v "W")
    (R : List (Nat × Bool)) (hR : ∀ p ∈ R, p.1 < v "dim")
    (hRa : ∀ p ∈ R, ∀ k < v "W", p.1 ≠ v "base" + v "stride" * k ∧ p.1 ≠ v "cb" + k) :
    Triple (satCells (v "dim") ((zeroBandCells (v "cb") (v "W") ++ dataCells v x) ++ R)) C
      (satCells (v "dim") ((dataCells v 0 ++ recordCells v x) ++ R)) := by
  have hrec (k : Nat) (hk : k < v "W") : v "cb" + k < v "dim" := by
    have := hg.record_fit; omega
  have hIn : ∀ p ∈ (zeroBandCells (v "cb") (v "W") ++ dataCells v x) ++ R, p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; exact hrec k hk
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; exact hg.data_fit k (List.mem_range.mp hk)
    · exact hR p hp
  have hOut : ∀ p ∈ (dataCells v 0 ++ recordCells v x) ++ R, p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; exact hg.data_fit k (List.mem_range.mp hk)
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; exact hrec k (List.mem_range.mp hk)
    · exact hR p hp
  apply triple_of_basis_support C _ _ hIn
  intro f hf
  set z0 := bitWord f (v "dim") with hz0
  have hzlt : z0 < 2 ^ v "dim" := bitWord_lt f (v "dim")
  have hb := rows
  unfold Block at hb
  rw [row_binders] at hb
  have hxb : x < toN (SExpr.evalF de F c ((SExpr.lit 2).pow (.var "W"))) := by
    rw [valN_toN (valN_pow de F c _ _ 2 (v "W") (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hv _ (by simp [names]))))]
    exact hx
  let cc : Ctx := { c.withVar "x" (x : ℂ) with amps := ("α", dirac z0) :: c.amps }
  have hcc : Values cc v := hv.bind "x" (by simp [names]) _
  have hxv : cc.lookupVar "x" = (x : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have hamp : ∀ z, cc.lookupAmp "α" z = dirac z0 z := by
    intro z; simp [cc, Ctx.lookupAmp]
  have hB : BlockAt mzRow de F cc (v "dim") C :=
    hb x hxb (dirac z0) (requires_of_geometry de F v cc hcc hg)
  have hin : f_to_vec (v "dim") (lin v x z0) = f_to_vec (v "dim") f := by
    apply f_to_vec_congr
    intro q hq
    by_cases hr : ∃ k < v "W", q = v "cb" + k
    · obtain ⟨k, hk, rfl⟩ := hr
      rw [lin_rec v hg x z0 k hk]
      exact (hf _ (List.mem_append_left _ (List.mem_append_left _
        ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)))).symm
    · by_cases hd : ∃ k < v "W", q = v "base" + v "stride" * k
      · obtain ⟨k, hk, rfl⟩ := hd
        rw [lin_rail v hg x z0 k hk]
        exact (hf _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))).symm
      · rw [lin_off v x z0 q (fun k hk ↦ ⟨fun he ↦ hd ⟨k, hk, he⟩, fun he ↦ hr ⟨k, hk, he⟩⟩),
          spect_at v z0 q hq, hz0, testBit_bitWord f (v "dim") q hq]
  have hpre : Ket.toVec de F cc (v "dim") (fam inW) = f_to_vec (v "dim") f := by
    rw [fam_vector de F cc v hcc inW rfl (lin v x) (basis_in de F cc v hcc hg x hxv)]
    simp only [hamp]
    rw [dirac_sum _ z0 hzlt, hin]
  have hpost : Ket.toVec de F cc (v "dim") (fam outW) = f_to_vec (v "dim") (lout v x z0) := by
    rw [fam_vector de F cc v hcc outW rfl (lout v x) (basis_out de F cc v hcc hg x hxv)]
    simp only [hamp]
    rw [dirac_sum _ z0 hzlt]
  have hA : AssertionHolds de F cc (v "dim") mzRow.assumes (outerOf (v "dim") f f) := by
    change satisfiesKetStab de F cc (v "dim") (fam inW) (outerOf (v "dim") f f)
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (names_in de F cc v hcc hg), hpre]
    rfl
  have hE := hB _ hA
  change satisfiesKetStab de F cc (v "dim") (fam outW) _ at hE
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (names_out de F cc v hcc hg), hpost] at hE
  change c_eval C (outerOf (v "dim") f f) = outerOf (v "dim") _ _ at hE
  rw [hE]
  have hlab : ∀ p ∈ (dataCells v 0 ++ recordCells v x) ++ R, lout v x z0 p.1 = p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        rw [lout_rail v x z0 k (List.mem_range.mp hk), Nat.zero_testBit]
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        exact lout_rec v hg x z0 k (List.mem_range.mp hk)
    · rw [lout_off v x z0 p.1 (hRa p hp), spect_at v z0 p.1 (hR p hp), hz0,
        testBit_bitWord f (v "dim") p.1 (hR p hp)]
      exact hf p (List.mem_append_right _ hp)
  exact satCells_outerOf _ hOut _ _ hlab hlab

/-! ### Caller frames from the row -/

/-- A row-derived frame: a callee's input cells `L` become its output cells `M`, and any cells
satisfying the row's spectator condition `A` are retained. -/
theorem extend_row {dim : Nat} {C : BaseCom dim} {L M I O : List (Nat × Bool)}
    (A : Nat → Prop)
    (h : ∀ R : List (Nat × Bool), (∀ p ∈ R, p.1 < dim) → (∀ p ∈ R, A p.1) →
      Triple (satCells dim (L ++ R)) C (satCells dim (M ++ R)))
    (hI : ∀ p ∈ I, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim)
    (hin : ∀ p ∈ L, p ∈ I)
    (hout : ∀ p ∈ O, p ∈ M ∨ (p ∈ I ∧ A p.1)) :
    Triple (satCells dim I) C (satCells dim O) := by
  let R := O.filter (fun p ↦ p ∉ M)
  have hr (p : Nat × Bool) (hp : p ∈ R) : p ∈ I ∧ A p.1 := by
    have hh := List.mem_filter.mp hp
    exact (hout p hh.1).resolve_left (of_decide_eq_true hh.2)
  have hR : ∀ p ∈ R, p.1 < dim := fun p hp ↦ hI p (hr p hp).1
  intro ρ hρ
  have hm := h R hR (fun p hp ↦ (hr p hp).2) ρ
    (satCells_of_sub dim I (L ++ R) hI (by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hin p hp
      · exact (hr p hp).1) ρ hρ)
  apply satCells_of_sub dim (M ++ R) O ?_ ?_ _ hm
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hM p hp
    · exact hR p hp
  · intro p hp
    by_cases hmm : p ∈ M
    · exact List.mem_append_left _ hmm
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simpa using hmm⟩)

/-- the row's spectator condition: off the measured rail and off the records -/
def railAvoid (v : String → Nat) (q : Nat) : Prop :=
  ∀ k < v "W", q ≠ v "base" + v "stride" * k ∧ q ≠ v "cb" + k

theorem dataCells_mod (v : String → Nat) (x : Nat) :
    dataCells v (x % 2 ^ v "W") = dataCells v x := by
  unfold dataCells
  refine List.map_congr_left (fun k hk ↦ ?_)
  simp only [Nat.testBit_mod_two_pow, decide_eq_true (List.mem_range.mp hk), Bool.true_and]

theorem recordCells_mod (v : String → Nat) (x : Nat) :
    recordCells v (x % 2 ^ v "W") = recordCells v x := by
  unfold recordCells
  refine List.map_congr_left (fun k hk ↦ ?_)
  simp only [Nat.testBit_mod_two_pow, decide_eq_true (List.mem_range.mp hk), Bool.true_and]

theorem out_fit (v : String → Nat) (hg : Geometry v) (x : Nat) :
    ∀ p ∈ dataCells v 0 ++ recordCells v x, p.1 < v "dim" := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    exact hg.data_fit k (List.mem_range.mp hk)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have := hg.record_fit
    have := List.mem_range.mp hk
    dsimp only
    omega

/-- The row consumed at any measured word, with retained caller cells `R`. -/
theorem row_cells_any (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hg : Geometry v) (C : BaseCom (v "dim")) (rows : Block mzRow de F c (v "dim") C)
    (x : Nat) (R : List (Nat × Bool)) (hR : ∀ p ∈ R, p.1 < v "dim")
    (hRa : ∀ p ∈ R, railAvoid v p.1) :
    Triple (satCells (v "dim") ((zeroBandCells (v "cb") (v "W") ++ dataCells v x) ++ R)) C
      (satCells (v "dim") ((dataCells v 0 ++ recordCells v x) ++ R)) := by
  have h := row_cells de F c v hv hg C rows (x % 2 ^ v "W") (Nat.mod_lt _ (Nat.two_pow_pos _))
    R hR hRa
  rwa [dataCells_mod, recordCells_mod] at h

/-- The row consumed with the caller's own cell lists: every output cell is produced by the
row (rail reset, records = `x`) or retained from the input off the rail and the records. -/
theorem row_frame (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hg : Geometry v) (C : BaseCom (v "dim")) (rows : Block mzRow de F c (v "dim") C)
    (x : Nat) (I O : List (Nat × Bool)) (hI : ∀ p ∈ I, p.1 < v "dim")
    (hin : ∀ p ∈ zeroBandCells (v "cb") (v "W") ++ dataCells v x, p ∈ I)
    (hout : ∀ p ∈ O, p ∈ dataCells v 0 ++ recordCells v x ∨ (p ∈ I ∧ railAvoid v p.1)) :
    Triple (satCells (v "dim") I) C (satCells (v "dim") O) :=
  extend_row (railAvoid v) (fun R hR hRa ↦ row_cells_any de F c v hv hg C rows x R hR hRa)
    hI (out_fit v hg x) hin hout

/-- The row consumed with an explicit retained list `R`. -/
theorem row_lists (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hg : Geometry v) (C : BaseCom (v "dim")) (rows : Block mzRow de F c (v "dim") C)
    (x : Nat) (R I O : List (Nat × Bool)) (hR : ∀ p ∈ R, p.1 < v "dim")
    (hRa : ∀ p ∈ R, railAvoid v p.1) (hI : ∀ p ∈ I, p.1 < v "dim")
    (hin : ∀ p ∈ (zeroBandCells (v "cb") (v "W") ++ dataCells v x) ++ R, p ∈ I)
    (hout : ∀ p ∈ O, p ∈ (dataCells v 0 ++ recordCells v x) ++ R) :
    Triple (satCells (v "dim") I) C (satCells (v "dim") O) := by
  intro ρ hρ
  have hm := row_cells_any de F c v hv hg C rows x R hR hRa ρ
    (satCells_of_sub _ I _ hI hin ρ hρ)
  refine satCells_of_sub _ _ O ?_ hout _ hm
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact out_fit v hg x p hp
  · exact hR p hp

/-- the canonical row context of a value map -/
def rowContext (v : String → Nat) : Ctx :=
  { vars := names.map (fun s ↦ (s, (v s : ℂ))) }

theorem rowContext_values (v : String → Nat) : Values (rowContext v) v := by
  intro s hs
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [rowContext, names, Ctx.lookupVar]

/-- `row_frame` at the lowered sweep, its row supplied by `block`. -/
theorem chain_frame (v : String → Nat) (hg : Geometry v) (x : Nat)
    (I O : List (Nat × Bool)) (hI : ∀ p ∈ I, p.1 < v "dim")
    (hin : ∀ p ∈ zeroBandCells (v "cb") (v "W") ++ dataCells v x, p ∈ I)
    (hout : ∀ p ∈ O, p ∈ dataCells v 0 ++ recordCells v x ∨ (p ∈ I ∧ railAvoid v p.1)) :
    Triple (satCells (v "dim") I)
      (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) (satCells (v "dim") O) :=
  row_frame ResourceProof.gDefs 0 (rowContext v) v (rowContext_values v) hg _
    (block _ _ _ v (rowContext_values v)) x I O hI hin hout

/-- `row_lists` at the lowered sweep, its row supplied by `block`. -/
theorem chain_lists (v : String → Nat) (hg : Geometry v) (x : Nat)
    (R I O : List (Nat × Bool)) (hR : ∀ p ∈ R, p.1 < v "dim")
    (hRa : ∀ p ∈ R, railAvoid v p.1) (hI : ∀ p ∈ I, p.1 < v "dim")
    (hin : ∀ p ∈ (zeroBandCells (v "cb") (v "W") ++ dataCells v x) ++ R, p ∈ I)
    (hout : ∀ p ∈ O, p ∈ (dataCells v 0 ++ recordCells v x) ++ R) :
    Triple (satCells (v "dim") I)
      (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) (satCells (v "dim") O) :=
  row_lists ResourceProof.gDefs 0 (rowContext v) v (rowContext_values v) hg _
    (block _ _ _ v (rowContext_values v)) x R I O hR hRa hI hin hout

#verify_clean geometry_of_requires
#verify_clean requires_of_geometry
#verify_clean basis_in
#verify_clean basis_out
#verify_clean fam_names_all
#verify_clean chain_pair
#verify_clean fold_lin
#verify_clean chain_family
#verify_clean input_density
#verify_clean blockAt
#verify_clean block
#verify_clean row_cells
#verify_clean row_is_parsed
#verify_clean extend_row
#verify_clean row_cells_any
#verify_clean row_frame
#verify_clean row_lists
#verify_clean chain_frame
#verify_clean chain_lists

end FormalRV.Audit.Gidney2025.HoareMzFramedRow

/-! ## The parsed row with its Born column

`mz_semantic` and `mz_parsed_contract` keep their declaration names in `HoareReadoutContracts`;
they moved here from `HoareReadoutCore` because the framed row's family lemmas live in this
module. -/

namespace FormalRV.Audit.Gidney2025.HoareReadoutContracts

open scoped Classical ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open SemanticProof MzOutcomes HoareOutcomes
open Matrix

/-- The parsed `mzDescending` row at one row context, its Born column included: the framed
family's state columns from `HoareMzFramedRow.blockAt`, and the record band, which every member
of the output family sets to `x`, read with probability one from a normalized input. -/
theorem mz_semantic (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (hg : Geometry v) (x : Nat) (hx : c.lookupVar "x" = (x : ℂ)) :
    SemanticAt gMzDescendingReq gDefs F c (v "dim")
      (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) := by
  have hv : HoareMzFramedRow.Values c v := hc.values
  have hOK := mz_comOK v hg
  have hrow := HoareMzFramedRow.blockAt gDefs F c v hv hg x hx
  rw [HoareMzFramedRow.row_is_parsed] at hrow
  apply semanticAt_of_comOK hOK ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
  intro ρ hρ
  have hin : ρ = superOf (v "dim") (Finset.range (2 ^ v "dim")) (fun z ↦ c.lookupAmp "α" z)
      (HoareMzFramedRow.lin v x) := by
    apply HoareMzFramedRow.input_density gDefs F c v hv hg x hx ρ
    rw [HoareMzFramedRow.row_is_parsed]
    exact hρ.2.1
  have hfit : ∀ p ∈ wordBandCells (v "cb") (v "W") x, p.1 < v "dim" := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have := hg.record_fit
    have := List.mem_range.mp hk
    dsimp only
    omega
  have hl (z : Nat) : ∀ p ∈ wordBandCells (v "cb") (v "W") x,
      HoareMzFramedRow.lout v x z p.1 = p.2 := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    exact HoareMzFramedRow.lout_rec v hg x z k (List.mem_range.mp hk)
  have hrecord : satCells (v "dim") (wordBandCells (v "cb") (v "W") x)
      (c_eval (mzChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) ρ) := by
    rw [hin, HoareMzFramedRow.chain_family v hg x]
    unfold superOf
    exact satCells_sum _ _ (fun i _ ↦ satCells_sum _ _ (fun j _ ↦
      satCells_smul _ (satCells_outerOf _ hfit _ _ (hl i) (hl j))))
  refine ⟨⟨hrow ρ hρ.2.1, fun p hp ↦ (List.not_mem_nil hp).elim⟩, ?_⟩
  have hp := wordBandCells_probability _ _ _ _ _ hrecord (validState_preserved hOK ρ hρ.1).2
  unfold specOutcomes
  rw [mz_outcomes_pin]
  change (bandReadsProb _ _ _ _).re = (SExpr.evalF gDefs F c (.lit 1)).re
  rw [mz_c_wires gDefs F c (v "W") (v "cb")
    (valN_var _ _ _ _ _ (hc.values _ (by simp [names])))
    (valN_var _ _ _ _ _ (hc.values _ (by simp [names]))) hc.record_base,
    valN_toN (valN_var _ _ _ _ _ hx)]
  have hwire : FormalRV.QParamSpec.QParamSpec.Bridge.recWires (v "cb") (v "W") =
      strideWires (v "cb") 1 (v "W") := by
    simp only [FormalRV.QParamSpec.QParamSpec.Bridge.recWires, strideWires, Nat.one_mul]
  rw [hwire, hp, evalF_lit_any]
  norm_num

/-- Every source binder row, attached to the real parsed gadget call. -/
theorem mz_parsed_contract (F G : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c)
    (env : VarEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets [] (G + 6) env
        (.call "mzDescending" [.lit (v "W"), .lit (v "base"), .lit (v "stride"), .lit (v "cb")]
          .idM)).toBaseCom [] (v "dim") env 0 = some C ∧
      underBinders gDefs F gMzDescendingReq.binders c (fun cc ↦
        SProp'.holds gDefs F cc gMzDescendingReq.requires →
          SemanticAt gMzDescendingReq gDefs F cc (v "dim") C) := by
  refine ⟨_, mzDescending_lower _ _ _ _ _ G env, ?_⟩
  have hb : gMzDescendingReq.binders =
      [("x", some ((SExpr.lit 2).pow (.var "W"))), ("α", none)] := rfl
  rw [hb]
  intro x _ g hr
  have hc' : RowCtx v { c.withVar "x" (x : ℂ) with amps := ("α", g) :: c.amps } :=
    ⟨(hc.bind "x" (by simp [names]) (x : ℂ)).values, hc.record_base⟩
  exact mz_semantic F v _ hc' (geometry_of_requires F v _ hc' hr) x
    (by simp [Ctx.withVar, Ctx.lookupVar])

#verify_clean mz_semantic
#verify_clean mz_parsed_contract

end FormalRV.Audit.Gidney2025.HoareReadoutContracts
