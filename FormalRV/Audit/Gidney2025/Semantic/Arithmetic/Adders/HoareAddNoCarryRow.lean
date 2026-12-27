import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarryChain
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import Mathlib.Data.Finset.Dedup
import FormalRV.QParamSpec.Hoare.Coherent.CoherentCells
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareLookupAddWriters

/-!
# `gidneyAddNoCarry`'s placed coherent row, from its callees' rows

This module proves `gidneyAddNoCarry`'s placed coherent spectator-framed row,

  ∀ base < dim . Σ z < 2^dim . Σ a < 2^n . Σ b < 2^n . α(z + 2^dim*(a + 2^n*b)) *
    (|z⟩_q[0, base) ⊗ |a⟩ lane base+0 ⊗ |b⟩ lane base+1 ⊗ |0⟩ lane base+2
    ⊗ |z >> (base+3n)⟩_q[base+3n, cb) ⊗ |0⟩_q[cb, cb+(n-1)) ⊗ |z >> (cb+(n-1))⟩_q[cb+(n-1), dim))
  ↦ the same with |(a+b) % 2^n⟩ on lane base+1 and the record band unnamed,

at the lowered body placed at `base`, from the placed rows of its callees alone (`gidneyForwardProp`,
`finalCxCascade`, `gidneyMeasInteriorRev`, `gidneyMeasFirstRev`) through `HoareAddNoCarryChain.chainP`:
`placed_block` and `block`. The body's own structure, lowered by `MeasAdderShared.g_addNoCarry_lower` at the
placement, is the only body read. `cells_of_row` reads the basis cells off the row: the data lanes go from
`(a, x, 0)` to `(a, (a+x) % 2^W, 0)`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareAddNoCarryRow

open scoped BigOperators Matrix ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.Examples.MeasAdder (vFwdNat vCasNat fpCell maDefs ma_vFwd_value ma_vCas_value)
open FormalRV.QParamSpec.QParamSpec.DefCongr
open GEWordContract (word wordKet PairAction MargAction ampCtx)
open HoareAddNoCarryChain
open HoareAddNoCarryLabels
open ResourceProof (gDefs gGadgets)
open FormalRV.Audit.Gidney2025.PlacedWords (placeW testBit_placeW placeW_comp placeW_div
  placeW_mod placedE placed_value shr_value base_value dim_value)
open FormalRV.Examples.MeasAdder.Spec (shiftMap)

/-! ### The parsed row -/

def recEnd : SExpr := (SExpr.var "cb").add ((SExpr.var "n").sub (.lit 1))

def spectHi : Writer := .ketE ((SExpr.var "z").shr recEnd) (.range .q recEnd (.var "dim"))

def recW : Writer := .ketConst false (.range .q (.var "cb") recEnd)

def sumE : SExpr := ((SExpr.var "a").add (.var "b")).mod ((SExpr.lit 2).pow (.var "n"))

def ampE : SExpr :=
  .amp "α" ((SExpr.var "z").add (((SExpr.lit 2).pow (.var "dim")).mul
    ((SExpr.var "a").add (((SExpr.lit 2).pow (.var "n")).mul (.var "b")))))

def fam (W : Writer) : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (.sum "a" ((SExpr.lit 2).pow (.var "n"))
    (.sum "b" ((SExpr.lit 2).pow (.var "n")) (.smul ampE (.w W))))

/-! ### Labels of the family members -/

/-- the three data lanes at `q < 3n`: `a`, `b`, clean carries -/
def laneBit (a b q : Nat) : Bool :=
  if q % 3 = 0 then a.testBit (q / 3) else if q % 3 = 1 then b.testBit (q / 3) else false

/-- the member context `(z, a, b)` of the family -/
def memberCtx (c : Ctx) (z a b : Nat) : Ctx :=
  ((c.withVar "z" (z : ℂ)).withVar "a" (a : ℂ)).withVar "b" (b : ℂ)

structure Vals (c : Ctx) (dim n cb : Nat) : Prop where
  hdim : c.lookupVar "dim" = (dim : ℂ)
  hn : c.lookupVar "n" = (n : ℂ)
  hcb : c.lookupVar "cb" = (cb : ℂ)

theorem vals_member (c : Ctx) (dim n cb z a b : Nat) (h : Vals c dim n cb) :
    Vals (memberCtx c z a b) dim n cb := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [memberCtx] <;>
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_ne' _ _ _ _ (by decide),
      lookupVar_withVar_ne' _ _ _ _ (by decide)]
  · exact h.hdim
  · exact h.hn
  · exact h.hcb

theorem member_vars (c : Ctx) (z a b : Nat) :
    (memberCtx c z a b).lookupVar "z" = (z : ℂ) ∧ (memberCtx c z a b).lookupVar "a" = (a : ℂ) ∧
      (memberCtx c z a b).lookupVar "b" = (b : ℂ) := by
  refine ⟨?_, ?_, lookupVar_withVar_shadows _ _ _⟩
  · simp only [memberCtx]
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_ne' _ _ _ _ (by decide),
      lookupVar_withVar_shadows]
  · simp only [memberCtx]
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_shadows]

theorem shr_bit (z k q : Nat) (hq : k ≤ q) : (z / 2 ^ k).testBit (q - k) = z.testBit q := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show k + (q - k) = q by omega]

def enc (dim n z a b : Nat) : Nat := z + 2 ^ dim * (a + 2 ^ n * b)

theorem pow_value (F : Nat) (c : Ctx) (s : String) (k : Nat) (h : c.lookupVar s = (k : ℂ)) :
    SExpr.evalF gDefs F c ((SExpr.lit 2).pow (.var s)) = ((2 ^ k : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h)

theorem amp_value (F dim n cb z a b : Nat) (c : Ctx) (h : Vals c dim n cb) :
    SExpr.evalF gDefs F (memberCtx c z a b) ampE = c.lookupAmp "α" (enc dim n z a b) := by
  have hv := vals_member c dim n cb z a b h
  obtain ⟨hz, ha, hb⟩ := member_vars c z a b
  have hi : SExpr.evalF gDefs F (memberCtx c z a b) ((SExpr.var "z").add
      (((SExpr.lit 2).pow (.var "dim")).mul ((SExpr.var "a").add
        (((SExpr.lit 2).pow (.var "n")).mul (.var "b"))))) = ((enc dim n z a b : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz)
      (evalF_mul_nat _ _ _ _ _ _ _ (pow_value _ _ _ _ hv.hdim)
        (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ha)
          (evalF_mul_nat _ _ _ _ _ _ _ (pow_value _ _ _ _ hv.hn) (valN_var _ _ _ _ _ hb))))
  rw [ampE, evalF_amp, hi, toN_natCast]
  rfl

theorem sum_value (F dim n cb z a b : Nat) (c : Ctx) (h : Vals c dim n cb) :
    SExpr.evalF gDefs F (memberCtx c z a b) sumE = (((a + b) % 2 ^ n : Nat) : ℂ) := by
  have hv := vals_member c dim n cb z a b h
  obtain ⟨_, ha, hb⟩ := member_vars c z a b
  exact valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ha)
    (valN_var _ _ _ _ _ hb)) (pow_value _ _ _ _ hv.hn) (Nat.two_pow_pos _)

/-- the triple sum collapses to one amplitude per machine word -/
theorem collapse {dim : Nat} (S : Finset (Nat × Nat × Nat)) (amp : Nat × Nat × Nat → ℂ)
    (w : Nat × Nat × Nat → Nat) (hw : ∀ p ∈ S, w p < 2 ^ dim) (out : Nat → GEWordContract.Vec dim) :
    ∑ p ∈ S, amp p • out (w p) =
      ∑ x ∈ Finset.range (2 ^ dim), (∑ p ∈ S.filter (fun p ↦ w p = x), amp p) • out x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := w) (t := Finset.range (2 ^ dim))
    (fun p hp ↦ Finset.mem_range.mpr (hw p hp))]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun p hp ↦ ?_)
  rw [(Finset.mem_filter.mp hp).2]

def triples (dim n : Nat) : Finset (Nat × Nat × Nat) :=
  Finset.range (2 ^ dim) ×ˢ (Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n))

theorem triple_sum {dim n : Nat} (f : Nat → Nat → Nat → GEWordContract.Vec dim) :
    ∑ z ∈ Finset.range (2 ^ dim), ∑ a ∈ Finset.range (2 ^ n), ∑ b ∈ Finset.range (2 ^ n),
      f z a b = ∑ p ∈ triples dim n, f p.1 p.2.1 p.2.2 := by
  simp only [triples, Finset.sum_product]

/-! ### The wires the two families name -/

theorem mem_sum_wires (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String) (bd : SExpr) (k : Ket)
    (q : Nat) : q ∈ Ket.wires de fuel c (.sum v bd k) ↔
      ∃ j, j < toN (SExpr.evalF de fuel c bd) ∧ q ∈ Ket.wires de fuel (c.withVar v (j : ℂ)) k := by
  rw [Ket.wires, List.mem_flatMap]
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton]
  constructor
  · rintro ⟨a, ⟨j, hj, rfl⟩, hq⟩
    exact ⟨j, hj, hq⟩
  · rintro ⟨j, hj, hq⟩
    exact ⟨(j : ℂ), ⟨j, hj, rfl⟩, hq⟩

theorem fam_mem (F dim n cb : Nat) (c : Ctx) (h : Vals c dim n cb) (W : Writer)
    (P : Nat → Prop)
    (hW : ∀ z a b q : Nat, q ∈ Writer.wires gDefs F (memberCtx c z a b) W ↔ P q) (q : Nat) :
    q ∈ Ket.wires gDefs F c (fam W) ↔ P q := by
  have hz1 : ∀ z : Nat, (c.withVar "z" (z : ℂ)).lookupVar "n" = (n : ℂ) := fun z ↦ by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.hn
  have hz2 : ∀ z a : Nat, ((c.withVar "z" (z : ℂ)).withVar "a" (a : ℂ)).lookupVar "n" =
      (n : ℂ) := fun z a ↦ by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hz1 z
  rw [fam, mem_sum_wires, valN_toN (pow_value F c "dim" dim h.hdim)]
  constructor
  · rintro ⟨z, _, hq⟩
    rw [mem_sum_wires, valN_toN (pow_value F _ "n" n (hz1 z))] at hq
    obtain ⟨a, _, hq⟩ := hq
    rw [mem_sum_wires, valN_toN (pow_value F _ "n" n (hz2 z a))] at hq
    obtain ⟨b, _, hq⟩ := hq
    exact (hW z a b q).mp hq
  · intro hq
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    rw [mem_sum_wires, valN_toN (pow_value F _ "n" n (hz1 0))]
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    rw [mem_sum_wires, valN_toN (pow_value F _ "n" n (hz2 0 0))]
    exact ⟨0, Nat.two_pow_pos _, (hW 0 0 0 q).mpr hq⟩

theorem recsD_nodup (cb : Nat) : ∀ k, (recsD cb k).Nodup
  | 0 => List.nodup_nil
  | k+1 => List.nodup_cons.mpr ⟨fun hm ↦ by have := (mem_recsD cb k _).mp hm; omega,
      recsD_nodup cb k⟩

/-! ### The callee rows at the adder's three calls -/

/-- the context the adder's calls are read at: `dim`, `nSeg = J+1`, `n = J+2` -/
def callCtx (c : Ctx) (dim J : Nat) : Ctx :=
  { c with vars := [("dim", (dim : ℂ)), ("nSeg", ((J+1 : Nat) : ℂ)),
      ("n", ((J+2 : Nat) : ℂ))] ++ c.vars }

theorem callCtx_dim (c : Ctx) (dim J : Nat) :
    (callCtx c dim J).lookupVar "dim" = (dim : ℂ) := by simp [callCtx, Ctx.lookupVar]

theorem callCtx_nSeg (c : Ctx) (dim J : Nat) :
    (callCtx c dim J).lookupVar "nSeg" = ((J+1 : Nat) : ℂ) := by
  simp [callCtx, Ctx.lookupVar]

theorem callCtx_n (c : Ctx) (dim J : Nat) :
    (callCtx c dim J).lookupVar "n" = ((J+2 : Nat) : ℂ) := by
  simp [callCtx, Ctx.lookupVar]

theorem cascade_command (dim n : Nat) : gateCom dim (HoareForwardSource.cascadeGate n) =
    (List.range n).foldl (fun acc k ↦ Com.useq acc
      (Com.embedU (BaseUCom.CNOT (0 + 3 * k) (0 + (3 * k + 1))))) Com.cskip := by
  rw [HoareForwardSource.cascadeGate, gateCom_ascGate_eq_foldl]
  congr 1
  funext acc k
  simp [gateCom]

/-- the adder's release trip `k` is the call whose row is `row (branch J k)` -/
theorem release_command (dim J cb k : Nat) :
    MeasAdderShared.ncCell dim 0 (J+2) cb k =
      HoareReverseSource.command (branch J k) (vals dim J cb k) := by
  rw [MeasAdderShared.ncCell_eq_maCells]
  unfold branch
  by_cases h : J - k = 0
  · rw [ite_eq_left (by omega : J + 2 - 2 - k = 0), ite_eq_left h]
    show FormalRV.Examples.MeasAdder.maFirstRevComAt dim 0 (cb + k) =
      FormalRV.Examples.MeasAdder.maFirstRevCom dim (vals dim J cb k "cb")
    rw [vals_cb]
    rfl
  · rw [ite_eq_right (by omega : ¬(J + 2 - 2 - k = 0)), ite_eq_right h]
    show FormalRV.Examples.MeasAdder.maIntRevComAt dim 0 (J + 2 - 2 - k) (cb + k) =
      FormalRV.Examples.MeasAdder.maIntRevCom dim (vals dim J cb k "i") (vals dim J cb k "cb")
    rw [vals_i, vals_cb, FormalRV.Examples.MeasAdder.maIntRevComAt_zero,
      show J + 2 - 2 - k = J - k by omega]


theorem enc_inj {dim n z a b z' a' b' : Nat} (hz : z < 2 ^ dim) (hz' : z' < 2 ^ dim)
    (ha : a < 2 ^ n) (ha' : a' < 2 ^ n) (h : enc dim n z a b = enc dim n z' a' b') :
    z = z' ∧ a = a' ∧ b = b' := by
  unfold enc at h
  have h1 : z = z' := by
    have e := congrArg (· % 2 ^ dim) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hz'] at e
    exact e
  subst h1
  have h2 : a + 2 ^ n * b = a' + 2 ^ n * b' :=
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos dim) (Nat.add_left_cancel h)
  have h3 : a = a' := by
    have e := congrArg (· % 2 ^ n) h2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at e
    exact e
  subst h3
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) (Nat.add_left_cancel h2)⟩

theorem rail_mem (n r x i : Nat) (hi : i < n) :
    (3*i + r, x.testBit i) ∈ HoareAddNoCarry.rail n r x :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-! ### The placed row, parsed -/

/-- lane `r` of the adder at the placement: `[base+r, base+3*n+r : 3)` -/
def bandP (r : Nat) : Band :=
  .strided .q ((SExpr.var "base").add (.lit r))
    (((SExpr.var "base").add ((SExpr.lit 3).mul (.var "n"))).add (.lit r)) (.lit 3)

def lowW : Writer := .ketE (.var "z") (.range .q (.lit 0) (.var "base"))

def dataEndE : SExpr := (SExpr.var "base").add ((SExpr.lit 3).mul (.var "n"))

def spectLoP : Writer :=
  .ketE ((SExpr.var "z").shr dataEndE) (.range .q dataEndE (.var "cb"))

def inWP : Writer :=
  (((((lowW.tensor (.ketE (.var "a") (bandP 0))).tensor (.ketE (.var "b") (bandP 1))).tensor
    (.ketConst false (bandP 2))).tensor spectLoP).tensor recW).tensor spectHi

def outWP : Writer :=
  ((((lowW.tensor (.ketE (.var "a") (bandP 0))).tensor (.ketE sumE (bandP 1))).tensor
    (.ketConst false (bandP 2))).tensor spectLoP).tensor spectHi

theorem row_fieldsP : HoareAddNoCarry.row.binders = [("base", some (.var "dim")), ("α", none)] ∧
    HoareAddNoCarry.row.assumes = some { ket := fam inWP } ∧
      HoareAddNoCarry.row.ensures = some { ket := fam outWP } :=
  ⟨rfl, rfl, rfl⟩

/-- the placed row without its placement binder -/
def addB : SpecBlock := { HoareAddNoCarry.row with binders := [("α", none)] }

/-! ### Labels of the placed family members -/

theorem band_wiresP (F n r off : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ))
    (hb : c.lookupVar "base" = (off : ℂ)) :
    Band.wires gDefs F c (bandP r) = strideWires (off + r) 3 n := by
  rw [bandP, wires_strided_q _ _ _ _ _ _ (off + r) (off + 3 * n + r) 3
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hb) (evalF_lit_any _ _ _ _))
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hb)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))) (evalF_lit_any _ _ _ _))
    (evalF_lit_any _ _ _ _) (by decide)]
  congr 1
  omega

theorem basisOf_laneP (F n r off q : Nat) (c : Ctx) (e : SExpr) (v : Nat) (f : Nat → Bool)
    (hr : r < 3) (hn : c.lookupVar "n" = (n : ℂ)) (hb : c.lookupVar "base" = (off : ℂ))
    (he : SExpr.evalF gDefs F c e = (v : ℂ)) :
    basisOf gDefs F c (.ketE e (bandP r)) f q =
      if off ≤ q ∧ q < off + 3*n ∧ (q - off) % 3 = r then v.testBit ((q - off) / 3) else f q := by
  simp only [basisOf, band_wiresP F n r off c hn hb, valN_toN he]
  by_cases hq : off ≤ q ∧ q < off + 3*n ∧ (q - off) % 3 = r
  · rw [ite_eq_left hq]
    have h := writeBits_stride_at (off + r) 3 v (by decide) n f ((q - off) / 3) (by omega)
    rwa [show off + r + 3 * ((q - off) / 3) = q by omega] at h
  · rw [ite_eq_right hq]
    exact writeBits_stride_off (off + r) 3 v n f q (by intro i hi; omega)

theorem basisOf_laneConstP (F n r off q : Nat) (c : Ctx) (f : Nat → Bool) (hr : r < 3)
    (hn : c.lookupVar "n" = (n : ℂ)) (hb : c.lookupVar "base" = (off : ℂ)) :
    basisOf gDefs F c (.ketConst false (bandP r)) f q =
      if off ≤ q ∧ q < off + 3*n ∧ (q - off) % 3 = r then false else f q := by
  simp only [basisOf, band_wiresP F n r off c hn hb]
  by_cases hq : off ≤ q ∧ q < off + 3*n ∧ (q - off) % 3 = r
  · rw [ite_eq_left hq]
    apply foldl_setAtBit_mem
    simp only [strideWires, List.mem_map, List.mem_range]
    exact ⟨(q - off) / 3, by omega, by omega⟩
  · rw [ite_eq_right hq]
    apply foldl_setAtC_notMem
    intro x hx
    simp only [strideWires, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    omega

/-- the placed member `(z, a, b)`: `z` below the placement, the lanes, `z` above, a clean
record band -/
def inLP (off n cb z a b : Nat) (q : Nat) : Bool :=
  if q < off then z.testBit q
  else if q < off + 3*n then laneBit a b (q - off)
  else if cb ≤ q ∧ q < cb + (n-1) then false else z.testBit q

theorem base_member (c : Ctx) (off z a b : Nat) (hb : c.lookupVar "base" = (off : ℂ)) :
    (memberCtx c z a b).lookupVar "base" = (off : ℂ) := by
  simp only [memberCtx]
  rw [lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_ne' _ _ _ _ (by decide),
    lookupVar_withVar_ne' _ _ _ _ (by decide)]
  exact hb

/-- the basis label a member of either placed family writes -/
theorem member_wordP (F dim n cb off z a b : Nat) (c : Ctx) (h : Vals c dim n cb)
    (hbase : c.lookupVar "base" = (off : ℂ)) (hn : 1 ≤ n) (hcb : off + 3*n ≤ cb)
    (_hd : cb + (n-1) ≤ dim) (bv : Nat) (B : SExpr)
    (hB : SExpr.evalF gDefs F (memberCtx c z a b) B = (bv : ℂ)) (withRec : Bool) :
    f_to_vec dim (basisOf gDefs F (memberCtx c z a b)
      (if withRec then
        (((((lowW.tensor (.ketE (.var "a") (bandP 0))).tensor (.ketE B (bandP 1))).tensor
          (.ketConst false (bandP 2))).tensor spectLoP).tensor recW).tensor spectHi
      else
        ((((lowW.tensor (.ketE (.var "a") (bandP 0))).tensor (.ketE B (bandP 1))).tensor
          (.ketConst false (bandP 2))).tensor spectLoP).tensor spectHi)
      (fun _ ↦ false)) = word dim (bitWord (inLP off n cb z a bv) dim) := by
  have hv := vals_member c dim n cb z a b h
  have hb0 := base_member c off z a b hbase
  obtain ⟨hz, ha, _⟩ := member_vars c z a b
  have eE : SExpr.evalF gDefs F (memberCtx c z a b) dataEndE = ((off + 3*n : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hb0)
      (evalF_mul_nat _ _ _ _ _ 3 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hn))
  have eR : SExpr.evalF gDefs F (memberCtx c z a b) recEnd = ((cb + (n-1) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb)
      (valN_sub _ _ _ _ _ n 1 (valN_var _ _ _ _ _ hv.hn) (evalF_lit_any _ _ _ _) hn)
  have eZ := valN_var gDefs F (memberCtx c z a b) "z" z hz
  have eA := valN_var gDefs F (memberCtx c z a b) "a" a ha
  apply f_to_vec_congr
  intro q hq
  rw [testBit_bitWord _ dim q hq]
  have hlow := fun (f : Nat → Bool) ↦
    FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at gDefs F
      (memberCtx c z a b) (.var "z") (.lit 0) (.var "base") z 0 off q f eZ (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hb0)
  have hlo := fun (f : Nat → Bool) ↦
    FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at gDefs F
      (memberCtx c z a b) _ dataEndE (.var "cb") (z / 2 ^ (off + 3*n)) (off + 3*n) cb q f
      (valN_shr _ _ _ _ _ _ _ eZ eE) eE (valN_var _ _ _ _ _ hv.hcb)
  have hhi := fun (f : Nat → Bool) ↦
    FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at gDefs F
      (memberCtx c z a b) _ recEnd (.var "dim") (z / 2 ^ (cb + (n-1))) (cb + (n-1)) dim q f
      (valN_shr _ _ _ _ _ _ _ eZ eR) eR (valN_var _ _ _ _ _ hv.hdim)
  have hrec := fun (f : Nat → Bool) ↦
    FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeZero_at gDefs F
      (memberCtx c z a b) (.var "cb") recEnd cb (cb + (n-1)) q f (valN_var _ _ _ _ _ hv.hcb) eR
  unfold inLP laneBit
  cases withRec
  · simp only [Bool.false_eq_true, ite_false]
    show basisOf gDefs F _ spectHi (basisOf gDefs F _ spectLoP (basisOf gDefs F _
      (.ketConst false (bandP 2)) (basisOf gDefs F _ (.ketE B (bandP 1)) (basisOf gDefs F _
        (.ketE (.var "a") (bandP 0)) (basisOf gDefs F _ lowW (fun _ ↦ false)))))) q = _
    rw [spectHi, hhi, spectLoP, hlo, basisOf_laneConstP F n 2 off q _ _ (by decide) hv.hn hb0,
      basisOf_laneP F n 1 off q _ B bv _ (by decide) hv.hn hb0 hB,
      basisOf_laneP F n 0 off q _ _ a _ (by decide) hv.hn hb0 eA, lowW, hlow]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (rw [shr_bit _ _ _ (by omega)])
      | (rw [Nat.sub_zero])
      | skip
  · simp only [ite_true]
    show basisOf gDefs F _ spectHi (basisOf gDefs F _ recW (basisOf gDefs F _ spectLoP
      (basisOf gDefs F _ (.ketConst false (bandP 2)) (basisOf gDefs F _ (.ketE B (bandP 1))
        (basisOf gDefs F _ (.ketE (.var "a") (bandP 0))
          (basisOf gDefs F _ lowW (fun _ ↦ false))))))) q = _
    rw [spectHi, hhi, recW, hrec, spectLoP, hlo,
      basisOf_laneConstP F n 2 off q _ _ (by decide) hv.hn hb0,
      basisOf_laneP F n 1 off q _ B bv _ (by decide) hv.hn hb0 hB,
      basisOf_laneP F n 0 off q _ _ a _ (by decide) hv.hn hb0 eA, lowW, hlow]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (rw [shr_bit _ _ _ (by omega)])
      | (rw [Nat.sub_zero])
      | skip

#verify_clean member_wordP

/-! ### The placed family as a sum of machine words -/

def inWordP (dim off n cb z a b : Nat) : Nat := bitWord (inLP off n cb z a b) dim

theorem fam_toVecP (F dim n cb off : Nat) (c : Ctx) (h : Vals c dim n cb)
    (hbase : c.lookupVar "base" = (off : ℂ)) (hn : 1 ≤ n) (hcb : off + 3*n ≤ cb)
    (hd : cb + (n-1) ≤ dim) (out : Bool) :
    Ket.toVec gDefs F c dim (fam (if out then outWP else inWP)) =
      ∑ z ∈ Finset.range (2 ^ dim), ∑ a ∈ Finset.range (2 ^ n), ∑ b ∈ Finset.range (2 ^ n),
        c.lookupAmp "α" (enc dim n z a b) •
          word dim (inWordP dim off n cb z a (if out then (a + b) % 2 ^ n else b)) := by
  rw [fam, FormalRV.QParamSpec.Hoare.FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ _
    (pow_value F c "dim" dim h.hdim)]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  have hz1 : (c.withVar "z" (z : ℂ)).lookupVar "n" = (n : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact h.hn
  rw [FormalRV.QParamSpec.Hoare.FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ _
    (pow_value F _ "n" n hz1)]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  have hz2 : ((c.withVar "z" (z : ℂ)).withVar "a" (a : ℂ)).lookupVar "n" = (n : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hz1
  rw [FormalRV.QParamSpec.Hoare.FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ _
    (pow_value F _ "n" n hz2)]
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  change Ket.toVec gDefs F (memberCtx c z a b) dim (.smul ampE (.w _)) = _
  rw [toVec_smul, amp_value F dim n cb z a b c h]
  congr 1
  cases out
  · rw [toVec_of_isBasis _ _ _ _ _ rfl]
    have hB := valN_var gDefs F (memberCtx c z a b) "b" b (member_vars c z a b).2.2
    exact member_wordP F dim n cb off z a b c h hbase hn hcb hd b (.var "b") hB true
  · rw [toVec_of_isBasis _ _ _ _ _ rfl]
    exact member_wordP F dim n cb off z a b c h hbase hn hcb hd _ sumE
      (sum_value F dim n cb z a b c h) false

theorem inWordP_bits (dim off n cb z a b q : Nat) (hq : q < dim) :
    (inWordP dim off n cb z a b).testBit q = inLP off n cb z a b q := testBit_bitWord _ dim q hq

theorem inWordP_clean (dim J cb off z a b : Nat) (hcb : off + 3*(J+2) ≤ cb)
    (hd : cb + (J+1) ≤ dim) : CleanP J cb off (inWordP dim off (J+2) cb z a b) := by
  refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · rw [inWordP_bits _ _ _ _ _ _ _ _ (by omega), inLP, ite_eq_right (by omega), ite_eq_left (by omega),
      laneBit, show off + 3 * j + 2 - off = 3 * j + 2 by omega, ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · rw [inWordP_bits _ _ _ _ _ _ _ _ (by omega), inLP, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]

/-- the adder's word map on the placed members -/
theorem added_wordP (dim J cb off z a b : Nat) (hcb : off + 3*(J+2) ≤ cb)
    (hd : cb + (J+1) ≤ dim) :
    wkP J cb off (J+1) (inWordP dim off (J+2) cb z a b) =
      inWordP dim off (J+2) cb z a ((a + b) % 2 ^ (J+2)) := by
  have hx : inWordP dim off (J+2) cb z a b < 2 ^ dim := bitWord_lt _ dim
  have hcl := inWordP_clean dim J cb off z a b hcb hd
  obtain ⟨hbits, _, hlt⟩ := wk_propsP dim J cb off hcb hd _ hx hcl (J+1) le_rfl
  set f := Nat.testBit (inWordP dim off (J+2) cb z a b) with hf
  have hclean : ∀ j, j ≤ J + 1 → f (off + 3 * j + 2) = false := hcl.1
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hqd : q < dim
  · rw [hbits, inWordP_bits _ _ _ _ _ _ _ _ hqd]
    change addAct off J f q = _
    unfold inLP
    by_cases hlow : q < off
    · rw [ite_eq_left hlow, final_rest off J f hclean q (fun j hj ↦ by omega), hf,
        inWordP_bits _ _ _ _ _ _ _ _ hqd, inLP, ite_eq_left hlow]
    rw [ite_eq_right hlow]
    by_cases hq : q < off + 3*(J+2)
    · rw [ite_eq_left hq]
      unfold laneBit
      by_cases h0 : (q - off) % 3 = 0
      · have e := final_read off J f hclean ((q - off) / 3) (by omega)
        rw [show off + 3 * ((q - off) / 3) = q by omega] at e
        rw [e, hf, inWordP_bits _ _ _ _ _ _ _ _ hqd, inLP, ite_eq_right hlow, ite_eq_left hq, laneBit,
          ite_eq_left h0, ite_eq_left h0]
      · by_cases h1 : (q - off) % 3 = 1
        · have e := final_target_sum off J f hclean a b
            (fun j hj ↦ by
              rw [hf, inWordP_bits _ _ _ _ _ _ _ _ (by omega), inLP, ite_eq_right (by omega),
                ite_eq_left (by omega), laneBit, show off + 3 * j - off = 3 * j by omega,
                ite_eq_left (by omega), show 3 * j / 3 = j by omega])
            (fun j hj ↦ by
              rw [hf, inWordP_bits _ _ _ _ _ _ _ _ (by omega), inLP, ite_eq_right (by omega),
                ite_eq_left (by omega), laneBit, show off + 3 * j + 1 - off = 3 * j + 1 by omega,
                ite_eq_right (by omega), ite_eq_left (by omega), show (3 * j + 1) / 3 = j by omega])
            ((q - off) / 3) (by omega)
          rw [show off + 3 * ((q - off) / 3) + 1 = q by omega] at e
          rw [e, ite_eq_right h0, ite_eq_left h1, Nat.testBit_mod_two_pow, decide_eq_true (by omega),
            Bool.true_and]
        · have e := final_carry off J f hclean ((q - off) / 3) (by omega)
          rw [show off + 3 * ((q - off) / 3) + 2 = q by omega] at e
          rw [e, ite_eq_right h0, ite_eq_right h1]
    · rw [ite_eq_right hq, final_rest off J f hclean q (fun j hj ↦ by omega), hf,
        inWordP_bits _ _ _ _ _ _ _ _ hqd, inLP, ite_eq_right hlow, ite_eq_right hq]
  · have hp : 2 ^ dim ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
    have hy : inWordP dim off (J+2) cb z a ((a + b) % 2 ^ (J+2)) < 2 ^ dim := bitWord_lt _ dim
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hp)]

/-! ### The wires the two placed families name -/

theorem writer_memP (F dim n cb off z a b : Nat) (c : Ctx) (h : Vals c dim n cb)
    (hbase : c.lookupVar "base" = (off : ℂ)) (hn : 1 ≤ n) (hcb : off + 3*n ≤ cb)
    (hd : cb + (n-1) ≤ dim) (q : Nat) :
    (q ∈ Writer.wires gDefs F (memberCtx c z a b) inWP ↔ q < dim) ∧
    (q ∈ Writer.wires gDefs F (memberCtx c z a b) outWP ↔
      q < dim ∧ ¬(cb ≤ q ∧ q < cb + (n-1))) := by
  have hv := vals_member c dim n cb z a b h
  have hb0 := base_member c off z a b hbase
  have eE : SExpr.evalF gDefs F (memberCtx c z a b) dataEndE = ((off + 3*n : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hb0)
      (evalF_mul_nat _ _ _ _ _ 3 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hn))
  have eR : SExpr.evalF gDefs F (memberCtx c z a b) recEnd = ((cb + (n-1) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb)
      (valN_sub _ _ _ _ _ n 1 (valN_var _ _ _ _ _ hv.hn) (evalF_lit_any _ _ _ _) hn)
  have hlane : ∀ r, r < 3 → (q ∈ Band.wires gDefs F (memberCtx c z a b) (bandP r) ↔
      off ≤ q ∧ q < off + 3*n ∧ (q - off) % 3 = r) := by
    intro r hr
    rw [band_wiresP F n r off _ hv.hn hb0]
    simp only [strideWires, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro hq; exact ⟨(q - off) / 3, by omega, by omega⟩
  have hlow : q ∈ Writer.wires gDefs F (memberCtx c z a b) lowW ↔ q < off := by
    show q ∈ Band.wires _ _ _ _ ↔ _
    rw [wires_range_q gDefs F _ _ _ 0 off (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb0),
      FormalRV.QParamSpec.BasisRail.mem_stride1]
    omega
  have hlo : q ∈ Writer.wires gDefs F (memberCtx c z a b) spectLoP ↔ off + 3*n ≤ q ∧ q < cb := by
    show q ∈ Band.wires _ _ _ _ ↔ _
    rw [wires_range_q gDefs F _ _ _ (off + 3*n) cb eE (valN_var _ _ _ _ _ hv.hcb),
      FormalRV.QParamSpec.BasisRail.mem_stride1]
    omega
  have hrec : q ∈ Writer.wires gDefs F (memberCtx c z a b) recW ↔
      cb ≤ q ∧ q < cb + (n-1) := by
    show q ∈ Band.wires _ _ _ _ ↔ _
    rw [wires_range_q gDefs F _ _ _ cb (cb + (n-1)) (valN_var _ _ _ _ _ hv.hcb) eR,
      FormalRV.QParamSpec.BasisRail.mem_stride1]
    omega
  have hhi : q ∈ Writer.wires gDefs F (memberCtx c z a b) spectHi ↔
      cb + (n-1) ≤ q ∧ q < dim := by
    show q ∈ Band.wires _ _ _ _ ↔ _
    rw [wires_range_q gDefs F _ _ _ (cb + (n-1)) dim eR (valN_var _ _ _ _ _ hv.hdim),
      FormalRV.QParamSpec.BasisRail.mem_stride1]
    omega
  have h0 := hlane 0 (by decide)
  have h1 := hlane 1 (by decide)
  have h2 := hlane 2 (by decide)
  refine ⟨?_, ?_⟩
  · simp only [inWP, Writer.wires, List.mem_append, hlow, h0, h1, h2, hlo, hrec, hhi]
    constructor <;> intro hq <;> omega
  · simp only [outWP, Writer.wires, List.mem_append, hlow, h0, h1, h2, hlo, hhi]
    constructor <;> intro hq <;> omega

theorem in_names_allP (F dim n cb off : Nat) (c : Ctx) (h : Vals c dim n cb)
    (hbase : c.lookupVar "base" = (off : ℂ)) (hn : 1 ≤ n) (hcb : off + 3*n ≤ cb)
    (hd : cb + (n-1) ≤ dim) :
    restWires dim (Ket.wires gDefs F c (fam inWP)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
  exact hq.2 ((HoareAddNoCarryRow.fam_mem F dim n cb c h inWP (fun q ↦ q < dim)
    (fun z a b q ↦ (writer_memP F dim n cb off z a b c h hbase hn hcb hd q).1) q).mpr hq.1)

theorem out_rest_permP (F dim n cb off : Nat) (c : Ctx) (h : Vals c dim n cb)
    (hbase : c.lookupVar "base" = (off : ℂ)) (hn : 1 ≤ n) (hcb : off + 3*n ≤ cb)
    (hd : cb + (n-1) ≤ dim) :
    (restWires dim (Ket.wires gDefs F c (fam outWP))).Perm (recsD cb (n-1)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_range).filter _) (recsD_nodup cb _)
  ext w
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq, mem_recsD]
  rw [HoareAddNoCarryRow.fam_mem F dim n cb c h outWP _
    (fun z a b q ↦ (writer_memP F dim n cb off z a b c h hbase hn hcb hd q).2)]
  constructor
  · intro hw; omega
  · intro hw; omega

#verify_clean fam_toVecP
#verify_clean added_wordP
#verify_clean writer_memP

/-! ### The placed row from the placed chain -/

theorem clean_zeroP (J cb off : Nat) : CleanP J cb off 0 :=
  ⟨fun _ _ ↦ Nat.zero_testBit _, fun _ _ ↦ Nat.zero_testBit _⟩

open Classical in
/-- the admitted representative of a machine word at the placement -/
noncomputable def repP (J cb off : Nat) (x : Nat) : Nat := if CleanP J cb off x then x else 0

theorem rep_propsP (J cb off dim x : Nat) (hx : x < 2 ^ dim) :
    repP J cb off x < 2 ^ dim ∧ CleanP J cb off (repP J cb off x) := by
  unfold repP
  split
  · next hc => exact ⟨hx, hc⟩
  · exact ⟨Nat.two_pow_pos _, clean_zeroP J cb off⟩

theorem wk_recordsP (dim J cb off x : Nat) (hcb : off + 3*(J+2) ≤ cb) (hd : cb + (J+1) ≤ dim)
    (hx : x < 2 ^ dim) (hc : CleanP J cb off x) (w : Nat) (hw : cb ≤ w ∧ w < cb + (J+1)) :
    (wkP J cb off (J+1) x).testBit w = false := by
  obtain ⟨hb, _, _⟩ := wk_propsP dim J cb off hcb hd x hx hc (J+1) le_rfl
  have hrest := (rev_props off J (Nat.testBit x) _
    (cas_props off J _ (fun j hj ↦ hc.1 j hj)) (J+1) le_rfl).rest w (fun j hj ↦ by omega)
  rw [hb, hrest]
  have := hc.2 (w - cb) (by omega)
  rwa [show cb + (w - cb) = w by omega] at this

/-- The placed row at one placement, from the three placed callee actions. -/
theorem block_of_partsP (F dim n cb off : Nat) (c : Ctx) (h : Vals c dim n cb)
    (hbase : c.lookupVar "base" = (off : ℂ))
    (Cf Cc : BaseCom dim) (Cr : Nat → BaseCom dim)
    (hparts : 2 ≤ n → off + 3*n ≤ cb → cb + (n-1) ≤ dim →
      PairAction Cf id (fun z ↦ word dim (placeW off (vFwdNat (n-2)) z)) ∧
      PairAction Cc id (fun z ↦ word dim (placeW off (vCasNat n) z)) ∧
      ∀ k, k < n - 1 → MargAction (Cr k) (inpP (n-2) cb off k) [cb + k] (outP (n-2) cb off k)) :
    Block addB gDefs F c dim (Com.useq Cf (Com.useq Cc
      ((List.range (n-1)).foldl (fun acc k ↦ Com.useq acc (Cr k)) Com.cskip))) := by
  unfold Block
  intro α hreq
  have hv : Vals (ampCtx c α) dim n cb := ⟨h.hdim, h.hn, h.hcb⟩
  have hba : (ampCtx c α).lookupVar "base" = (off : ℂ) := hbase
  have hn2 : 2 ≤ n := le_of_holds _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hn)
    hreq.1
  have hsep : off + 3*n ≤ cb := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hba)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hv.hn)))
    (valN_var _ _ _ _ _ hv.hcb) hreq.2.1
  have hfit : cb + (n-1) ≤ dim := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hcb)
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hv.hn) (evalF_lit_any _ _ _ _) (by omega)))
    (valN_var _ _ _ _ _ hv.hdim) hreq.2.2
  obtain ⟨hf, hc, hr⟩ := hparts hn2 hsep hfit
  obtain ⟨J, rfl⟩ : ∃ J, n = J + 2 := ⟨n - 2, by omega⟩
  have hJ : J + 2 - 1 = J + 1 := by omega
  have hJ2 : J + 2 - 2 = J := by omega
  rw [hJ2] at hf hr
  rw [hJ] at hr hfit ⊢
  intro ρ hρ
  set amp : Nat × Nat × Nat → ℂ := fun p ↦ α (enc dim (J+2) p.1 p.2.1 p.2.2) with hamp
  set wIn : Nat × Nat × Nat → Nat := fun p ↦ inWordP dim off (J+2) cb p.1 p.2.1 p.2.2 with hwIn
  set β : Nat → ℂ := fun x ↦ ∑ p ∈ (triples dim (J+2)).filter (fun p ↦ wIn p = x), amp p
    with hβ
  have hwlt : ∀ p ∈ triples dim (J+2), wIn p < 2 ^ dim := fun p _ ↦ bitWord_lt _ dim
  have hsupp : ∀ x, β x ≠ 0 → CleanP J cb off x := by
    intro x hx
    obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [← (Finset.mem_filter.mp hp).2]
    exact inWordP_clean dim J cb off _ _ _ hsep hfit
  have hrep : ∀ (out : Nat → GEWordContract.Vec dim),
      ∑ x ∈ Finset.range (2 ^ dim), β x • out (repP J cb off x) =
        ∑ x ∈ Finset.range (2 ^ dim), β x • out x := by
    intro out
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    by_cases hx : β x = 0
    · rw [hx, zero_smul, zero_smul]
    · rw [repP, ite_eq_left (hsupp x hx)]
  have hlook : (ampCtx c α).lookupAmp "α" = α := funext (GEWordContract.ampCtx_amp c α)
  have hin : Ket.toVec gDefs F (ampCtx c α) dim (fam inWP) = wordKet dim (repP J cb off) β := by
    have e := fam_toVecP F dim (J+2) cb off (ampCtx c α) hv hba (by omega) hsep hfit false
    simp only [Bool.false_eq_true, ite_false, hlook] at e
    rw [e, triple_sum (fun z a b ↦ α (enc dim (J+2) z a b) •
      word dim (inWordP dim off (J+2) cb z a b))]
    rw [collapse (triples dim (J+2)) amp wIn hwlt (fun x ↦ word dim x)]
    exact (hrep (fun x ↦ word dim x)).symm
  have hout : Ket.toVec gDefs F (ampCtx c α) dim (fam outWP) =
      wordKet dim (fun x ↦ wkP J cb off (J+1) (repP J cb off x)) β := by
    have e := fam_toVecP F dim (J+2) cb off (ampCtx c α) hv hba (by omega) hsep hfit true
    simp only [ite_true, hlook] at e
    rw [e, triple_sum (fun z a b ↦ α (enc dim (J+2) z a b) •
      word dim (inWordP dim off (J+2) cb z a ((a + b) % 2 ^ (J+2))))]
    have hadd : ∀ p ∈ triples dim (J+2),
        α (enc dim (J+2) p.1 p.2.1 p.2.2) •
          word dim (inWordP dim off (J+2) cb p.1 p.2.1 ((p.2.1 + p.2.2) % 2 ^ (J+2))) =
        amp p • word dim (wkP J cb off (J+1) (wIn p)) := by
      intro p _
      rw [hwIn, hamp]
      dsimp only
      rw [added_wordP dim J cb off _ _ _ hsep hfit]
    rw [Finset.sum_congr rfl hadd, collapse (triples dim (J+2)) amp wIn hwlt
      (fun x ↦ word dim (wkP J cb off (J+1) x))]
    exact (hrep (fun x ↦ word dim (wkP J cb off (J+1) x))).symm
  have hA : addB.assumes = some { ket := fam inWP } := row_fieldsP.2.1
  have hE : addB.ensures = some { ket := fam outWP } := row_fieldsP.2.2
  have hs : satisfiesKetStab gDefs F (ampCtx c α) dim (fam inWP) ρ := by
    have h' := hρ
    unfold AssertionHolds at h'
    rw [hA] at h'
    exact h'
  have hρ' := (satisfiesKetStab_eq_full gDefs F _ dim _ ρ
    (in_names_allP F dim (J+2) cb off (ampCtx c α) hv hba (by omega) hsep (by omega))).mp hs
  show postHolds gDefs F (ampCtx c α) dim addB.ensures addB.ensures (c_eval _ ρ)
  rw [hE]
  change forgetRest dim (restWires dim (Ket.wires gDefs F (ampCtx c α) (fam outWP)))
      (c_eval _ ρ) =
    forgetRest dim (restWires dim (Ket.wires gDefs F (ampCtx c α) (fam outWP)))
      (Ket.toVec gDefs F (ampCtx c α) dim (fam outWP) *
        (Ket.toVec gDefs F (ampCtx c α) dim (fam outWP))ᴴ)
  have hperm := out_rest_permP F dim (J+2) cb off (ampCtx c α) hv hba (by omega) hsep (by omega)
  rw [hJ] at hperm
  rw [GEWordContract.forgetRest_perm dim hperm, GEWordContract.forgetRest_perm dim hperm,
    hρ', hin, hout]
  rw [chainP dim J cb off hsep hfit Cf Cc Cr hf hc hr β (repP J cb off)
    (fun x hx ↦ rep_propsP J cb off dim x hx)]
  refine (GEWordContract.forgetRest_wordKet_clean _ (fun w hw ↦ by
    have := (mem_recsD cb (J+1) w).mp hw; omega) _ β (fun x hx w hw ↦ ?_)).symm
  exact wk_recordsP dim J cb off _ hsep hfit (rep_propsP J cb off dim x hx).1
    (rep_propsP J cb off dim x hx).2 w ((mem_recsD cb (J+1) w).mp hw)

#verify_clean block_of_partsP

/-! ### The callee rows at the adder's placed calls -/

open HoareForwardSource (gidneyForwardPropRow finalCxCascadeRow gidneyForwardProp_block
  finalCxCascade_block)
open HoareReverseSource (restB source_fields_P placed_row commandAt GeometryAt clsExprP
  valueExprP cls_value_P word_value_P requires_of_geometry_P ReverseCell clsVal)

/-- what `gidneyForwardProp`'s placed row says of the command its placed call lowers to -/
theorem prop_pairsP (dim J off : Nat) (c : Ctx) (hoff : off < dim) (hd : off + 3*(J+2) ≤ dim) :
    PairAction ((List.range (J+1)).foldl (fun acc k ↦ Com.useq acc (fpCell dim off k)) Com.cskip)
      (fun z ↦ z) (fun z ↦ word dim (placeW off (vFwdNat J) z)) := by
  have hc := callCtx_nSeg c dim J
  have hdim := callCtx_dim c dim J
  have hb := block_of_placedRow gidneyForwardPropRow gDefs _ _ dim [("α", none)] rfl _
    (gidneyForwardProp_block 0 dim (J+1) _ hc hdim) off hoff
  rw [Nat.add_sub_cancel] at hb
  have hc' : ((callCtx c dim J).withVar "base" (off : ℂ)).lookupVar "nSeg" = ((J+1 : Nat) : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hc
  exact GEWordContract.pairAction_of_block
    { gidneyForwardPropRow with binders := [("α", none)] } gDefs
    (0+(2*J+8)) dim _ _ (.var "z") (placedE "vFwd" [.sub (.var "nSeg") (.lit 1)]) (fun z ↦ z)
    (placeW off (vFwdNat J)) rfl rfl rfl (dim_value _ off dim hdim)
    (fun a z ↦ HoareForwardSource.z_value gDefs _ _ a z)
    (fun a z ↦ by
      rw [← evalF_defEnv_congr maDefs gDefs HoareForwardSource.names
        HoareForwardSource.definitions_agree HoareForwardSource.definitions_closed _ _
        (by simp [CallsWithin, SExpr.appsOf, HoareForwardSource.names, placedE]) _]
      refine placed_value _ _ a off z "vFwd" [.sub (.var "nSeg") (.lit 1)] (vFwdNat J)
        (base_value _ off) (ma_vFwd_value _ J 0 _ _ _ (fun f ↦ ?_)
          (fun f ↦ shr_value f _ a off z (base_value _ off)))
      have e := valN_sub maDefs f _ _ _ (J+1) 1
        (HoareForwardSource.var_value _ f _ a z "nSeg" (J+1) (by decide) hc')
        (evalF_lit_any _ _ _ _) (by omega)
      rwa [Nat.add_sub_cancel] at e)
    (fun a ↦ ⟨holds_le _ _ _ _ _ 1 (J+1) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hc') (by omega),
      holds_le _ _ _ _ _ _ dim (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ (base_value _ off)) (evalF_mul_nat _ _ _ _ _ 3 (J+1)
          (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hc'))) (evalF_lit_any _ _ _ _))
        (valN_var _ _ _ _ _ (dim_value _ off dim hdim)) (by omega)⟩) hb

theorem cascade_command_at (dim off n : Nat) :
    gateCom dim (FormalRV.Arithmetic.shiftGate off (HoareForwardSource.cascadeGate n)) =
      (List.range n).foldl (fun acc k ↦ Com.useq acc
        (Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1))))) Com.cskip := by
  rw [HoareForwardSource.cascadeGate, HoareForwardSource.shiftGate_ascGate, gateCom_ascGate_eq_foldl]
  congr 1
  funext acc k
  simp [gateCom, FormalRV.Arithmetic.shiftGate, Nat.add_comm]

/-- what `finalCxCascade`'s placed row says of the command its placed call lowers to -/
theorem cascade_pairsP (dim J off : Nat) (c : Ctx) (hoff : off < dim)
    (hd : off + 3*(J+2) ≤ dim) :
    PairAction (gateCom dim (FormalRV.Arithmetic.shiftGate off
        (HoareForwardSource.cascadeGate (J+2))))
      (fun z ↦ z) (fun z ↦ word dim (placeW off (vCasNat (J+2)) z)) := by
  have hc := callCtx_n c dim J
  have hdim := callCtx_dim c dim J
  have hb := block_of_placedRow finalCxCascadeRow gDefs _ _ dim [("α", none)] rfl _
    (finalCxCascade_block 0 dim (J+2) _ hc hdim) off hoff
  have hc' : ((callCtx c dim J).withVar "base" (off : ℂ)).lookupVar "n" = ((J+2 : Nat) : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hc
  exact GEWordContract.pairAction_of_block { finalCxCascadeRow with binders := [("α", none)] } gDefs
    (0+(2*(J+2)+5)) dim _ _ (.var "z") (placedE "vCas" [.var "n"]) (fun z ↦ z)
    (placeW off (vCasNat (J+2))) rfl rfl rfl (dim_value _ off dim hdim)
    (fun a z ↦ HoareForwardSource.z_value gDefs _ _ a z)
    (fun a z ↦ by
      rw [← evalF_defEnv_congr maDefs gDefs HoareForwardSource.names
        HoareForwardSource.definitions_agree HoareForwardSource.definitions_closed _ _
        (by simp [CallsWithin, SExpr.appsOf, HoareForwardSource.names, placedE]) _]
      exact placed_value _ _ a off z "vCas" [.var "n"] (vCasNat (J+2)) (base_value _ off)
        (ma_vCas_value _ (J+2) 0 _ _ _
          (fun f ↦ HoareForwardSource.var_value _ f _ a z "n" (J+2) (by decide) hc')
          (fun f ↦ shr_value f _ a off z (base_value _ off))))
    (fun a ↦ ⟨holds_le _ _ _ _ _ 1 (J+2) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hc') (by omega),
      holds_le _ _ _ _ _ _ dim (valN_sub _ _ _ _ _ (off + 3*(J+2)) 1
        (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (base_value _ off))
          (evalF_mul_nat _ _ _ _ _ 3 (J+2) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hc')))
        (evalF_lit_any _ _ _ _) (by omega))
        (valN_var _ _ _ _ _ (dim_value _ off dim hdim)) (by omega)⟩) hb

theorem branch_ne_last (J k : Nat) : branch J k ≠ .last := by
  unfold branch
  split <;> simp

theorem release_commandP (dim J cb k off : Nat) :
    MeasAdderShared.ncCell dim off (J+2) cb k =
      commandAt (branch J k) (HoareAddNoCarryChain.vals dim J cb k) off := by
  rw [MeasAdderShared.ncCell_eq_maCells]
  unfold branch
  by_cases h : J - k = 0
  · rw [ite_eq_left (by omega : J + 2 - 2 - k = 0), ite_eq_left h]
    show FormalRV.Examples.MeasAdder.maFirstRevComAt dim off (cb + k) =
      FormalRV.Examples.MeasAdder.maFirstRevComAt dim off
        (HoareAddNoCarryChain.vals dim J cb k "cb")
    rw [HoareAddNoCarryChain.vals_cb]
  · rw [ite_eq_right (by omega : ¬(J + 2 - 2 - k = 0)), ite_eq_right h]
    show FormalRV.Examples.MeasAdder.maIntRevComAt dim off (J + 2 - 2 - k) (cb + k) =
      FormalRV.Examples.MeasAdder.maIntRevComAt dim off
        (HoareAddNoCarryChain.vals dim J cb k "i") (HoareAddNoCarryChain.vals dim J cb k "cb")
    rw [HoareAddNoCarryChain.vals_i, HoareAddNoCarryChain.vals_cb,
      show J + 2 - 2 - k = J - k by omega]

/-- trip `k`'s placed marginal word action, from its placed relation-class row alone -/
theorem release_pairsP (dim J cb k off : Nat) (c : Ctx) (hk : k < J + 1)
    (hcb : off + 3*(J+2) ≤ cb) (hd : cb + (J+1) ≤ dim) (hoff : off < dim) :
    MargAction (MeasAdderShared.ncCell dim off (J+2) cb k) (inpP J cb off k) [cb + k]
      (outP J cb off k) := by
  set v := HoareAddNoCarryChain.vals dim J cb k with hvdef
  have hvi : v "i" = J - k := by rw [hvdef]; exact HoareAddNoCarryChain.vals_i dim J cb k
  have hvcb : v "cb" = cb + k := by rw [hvdef]; exact HoareAddNoCarryChain.vals_cb dim J cb k
  have hvdim : v "dim" = dim := by rw [hvdef]; exact HoareAddNoCarryChain.vals_dim dim J cb k
  have hbr := branch_ne_last J k
  have hG : GeometryAt (branch J k) off v := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hvi]; exact branch_ok J k
    · rw [hvi, hvcb]
      have := branch_width J k (by omega); omega
    · rw [hvcb, hvdim]; omega
  have hrow := block_of_placedRow (HoareReverseSource.row (branch J k)) gDefs (0+8)
    (HoareReverseSource.context c v) dim restB (source_fields_P _ hbr).1 _
    (placed_row (branch J k) hbr 0 c v) off hoff
  unfold Block at hrow
  have hrow' := hrow 0 (by rw [valN_toN (evalF_lit_any _ _ _ _)]; decide)
  let c0 : Ctx := ((HoareReverseSource.context c v).withVar "base" (off : ℂ)).withVar "s"
    ((0 : Nat) : ℂ)
  have lk : ∀ (nm : String), nm ≠ "s" → nm ≠ "base" →
      c0.lookupVar nm = (HoareReverseSource.context c v).lookupVar nm := fun nm h1 h2 ↦ by
    show (((HoareReverseSource.context c v).withVar "base" (off : ℂ)).withVar "s"
      ((0 : Nat) : ℂ)).lookupVar nm = _
    rw [lookupVar_withVar_ne' _ _ _ _ (Ne.symm h1), lookupVar_withVar_ne' _ _ _ _ (Ne.symm h2)]
  have hd0 : c0.lookupVar "dim" = (dim : ℂ) := by
    rw [lk _ (by decide) (by decide)]; exact HoareReverseSource.context_dim c v
  have hcb0 : c0.lookupVar "cb" = ((cb + k : Nat) : ℂ) := by
    rw [lk _ (by decide) (by decide), HoareReverseSource.context_cb, hvcb]
  have hi0 : c0.lookupVar "i" = ((J - k : Nat) : ℂ) := by
    rw [lk _ (by decide) (by decide), HoareReverseSource.context_i, hvi]
  have hb0 : c0.lookupVar "base" = (off : ℂ) := by
    show (((HoareReverseSource.context c v).withVar "base" (off : ℂ)).withVar "s"
      ((0 : Nat) : ℂ)).lookupVar "base" = _
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]
    exact lookupVar_withVar_shadows _ _ _
  have hs0 : c0.lookupVar "s" = ((0 : Nat) : ℂ) := lookupVar_withVar_shadows _ _ _
  have hG' : GeometryAt (branch J k) off v := hG
  have hp := HoareRelClassCore.clsPairs_of_blockAt
    { HoareReverseSource.row (branch J k) with binders := restB }
    gDefs (0+8) dim c0 _ (clsExprP (branch J k)) (valueExprP (branch J k)) (cb + k) 0
    (fun z ↦ clsVal (branch J k) (J - k) (z / 2 ^ off))
    (placeW off (HoareReverseSource.word (branch J k) (J - k)))
    (source_fields_P _ hbr).2.1 (source_fields_P _ hbr).2.2 hd0 hcb0 hs0 (by omega)
    (fun g z ↦ cls_value_P (branch J k) hbr 0 _ (J - k) off z
      (by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hi0)
      (by rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hb0)
      (lookupVar_withVar_shadows _ _ _) (by rw [← hvi]; exact hG.1))
    (fun g z ↦ word_value_P (branch J k) hbr 0 c0 g (J - k) off z hi0 hb0
      (by rw [← hvi]; exact hG.1))
    (fun g ↦ hrow' g (requires_of_geometry_P (branch J k) hbr (0+8) _ v off
      (by show c0.lookupVar "dim" = _; rw [hd0, hvdim])
      (by show c0.lookupVar "i" = _; rw [hi0, hvi])
      (by show c0.lookupVar "cb" = _; rw [hcb0, hvcb]) hb0 hG'))
  rw [release_commandP]
  exact HoareRelClassCore.margAction_of_clsPairs _ (cb + k) 0
    (fun z ↦ clsVal (branch J k) (J - k) (z / 2 ^ off))
    (placeW off (HoareReverseSource.word (branch J k) (J - k))) 0 (Nat.two_pow_pos _)
    ⟨by simp [clsVal_zero], Nat.zero_testBit _⟩ hp

/-- `gidneyAddNoCarry`'s placed row at its lowered body, from its callees' placed rows:
`gidneyForwardProp` and `finalCxCascade` (full-register rows) and, at every release trip,
`gidneyMeasInteriorRev`/`gidneyMeasFirstRev` (relation-class rows). -/
theorem placed_block (F dim n cb : Nat) (c : Ctx) (h : Vals c dim n cb) :
    PlacedRow HoareAddNoCarry.row gDefs F c dim
      (fun off ↦ ConstAdders.addNoCarryComAt dim off n cb) := by
  apply placedRow_of_blocks HoareAddNoCarry.row gDefs F c dim [("α", none)] rfl
  intro off hoff
  have hv : Vals (c.withVar "base" (off : ℂ)) dim n cb := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]
    · exact h.hdim
    · exact h.hn
    · exact h.hcb
  unfold ConstAdders.addNoCarryComAt
  apply block_of_partsP F dim n cb off _ hv (base_value c off) _ _
    (fun k ↦ MeasAdderShared.ncCell dim off n cb k)
  intro hn hcb hd
  obtain ⟨J, rfl⟩ : ∃ J, n = J + 2 := ⟨n - 2, by omega⟩
  rw [show J + 2 - 2 = J by omega, show J + 2 - 1 = J + 1 by omega]
  refine ⟨prop_pairsP dim J off c hoff (by omega), ?_, fun k hk ↦
    release_pairsP dim J cb k off c (by omega) hcb (by omega) hoff⟩
  rw [← cascade_command_at]
  exact cascade_pairsP dim J off c hoff (by omega)

#verify_clean prop_pairsP
#verify_clean cascade_pairsP
#verify_clean release_pairsP
#verify_clean placed_block

/-! ### The basis cells the row carries -/

/-- at a one-member amplitude table the placed family is that member's word -/
theorem fam_singleP (F dim n cb off : Nat) (c : Ctx) (h : Vals c dim n cb)
    (hbase : c.lookupVar "base" = (off : ℂ)) (hn : 1 ≤ n) (hcb : off + 3*n ≤ cb)
    (hd : cb + (n-1) ≤ dim) (z a b : Nat) (hz : z < 2 ^ dim) (ha : a < 2 ^ n)
    (hb : b < 2 ^ n) (out : Bool)
    (hα : c.lookupAmp "α" = fun i ↦ if i = enc dim n z a b then 1 else 0) :
    Ket.toVec gDefs F c dim (fam (if out then outWP else inWP)) =
      word dim (inWordP dim off n cb z a (if out then (a + b) % 2 ^ n else b)) := by
  rw [fam_toVecP F dim n cb off c h hbase hn hcb hd out, triple_sum (fun z' a' b' ↦
    c.lookupAmp "α" (enc dim n z' a' b') •
      word dim (inWordP dim off n cb z' a' (if out then (a' + b') % 2 ^ n else b')))]
  have hmem : (z, a, b) ∈ triples dim n := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hz, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩⟩
  rw [Finset.sum_eq_single_of_mem (z, a, b) hmem (fun p hp hne ↦ ?_)]
  · rw [hα]
    simp only [ite_eq_left trivial, one_smul]
  · rw [hα]
    have hp1 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hp2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1
    have hne' : enc dim n p.1 p.2.1 p.2.2 ≠ enc dim n z a b := by
      intro e
      obtain ⟨e1, e2, e3⟩ := enc_inj hp1 hz hp2 ha e
      exact hne (Prod.ext e1 (Prod.ext e2 e3))
    simp only [ite_eq_right hne', zero_smul]

/-- the basis cells of the row: the data lanes go from `(a, x, 0)` to `(a, (a+x) % 2^W, 0)`,
read off the placed row at placement `0` and a one-member amplitude table (the member's
spectators are the input's own bits) -/
theorem cells_of_row (dim W cb a x : Nat) (c : Ctx) (hW : 2 ≤ W) (hcb : 3*W ≤ cb)
    (hfit : cb + (W-1) ≤ dim) (ha : a < 2 ^ W) (hx : x < 2 ^ W) :
    CellStep dim (ConstAdders.addNoCarryCom dim W cb) (HoareAddNoCarry.inputCells W cb a x)
      (HoareAddNoCarry.dataCells W a ((a + x) % 2 ^ W)) := by
  have hL : ∀ p ∈ HoareAddNoCarry.inputCells W cb a x, p.1 < dim := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have := HoareAddNoCarry.dataCells_bound W a x p hp; omega
    · obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; dsimp; omega
  have hM : ∀ p ∈ HoareAddNoCarry.dataCells W a ((a + x) % 2 ^ W), p.1 < dim := by
    intro p hp
    have := HoareAddNoCarry.dataCells_bound W a _ p hp; omega
  apply triple_of_basis_support _ _ _ hL
  intro f hf
  have hlane : ∀ r x' i : Nat, (3*i + r, x'.testBit i) ∈ HoareAddNoCarry.inputCells W cb a x →
      f (3*i + r) = x'.testBit i := fun r x' i hm ↦ hf _ hm
  set z := bitWord f dim with hz_def
  have hz : z < 2 ^ dim := bitWord_lt f dim
  have hword : word dim (inWordP dim 0 W cb z a x) = f_to_vec dim f := by
    apply f_to_vec_congr
    intro q hq
    rw [inWordP_bits _ _ _ _ _ _ _ _ hq]
    unfold inLP
    rw [ite_eq_right (Nat.not_lt_zero q), Nat.zero_add, Nat.sub_zero]
    by_cases h3 : q < 3*W
    · rw [ite_eq_left h3]
      unfold laneBit
      have hq3 : q / 3 < W := by omega
      by_cases h0 : q % 3 = 0
      · rw [ite_eq_left h0]
        have e := hlane 0 a (q/3) (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (rail_mem W 0 a _ hq3))))
        rw [show 3 * (q/3) + 0 = q by omega] at e
        exact e.symm
      · by_cases h1 : q % 3 = 1
        · rw [ite_eq_right h0, ite_eq_left h1]
          have e := hlane 1 x (q/3) (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ (rail_mem W 1 x _ hq3))))
          rw [show 3 * (q/3) + 1 = q by omega] at e
          exact e.symm
        · rw [ite_eq_right h0, ite_eq_right h1]
          have e := hlane 2 0 (q/3) (List.mem_append_left _
            (List.mem_append_right _ (rail_mem W 2 0 _ hq3)))
          rw [show 3 * (q/3) + 2 = q by omega, Nat.zero_testBit] at e
          exact e.symm
    · rw [ite_eq_right h3]
      by_cases hr : cb ≤ q ∧ q < cb + (W-1)
      · rw [ite_eq_left hr]
        have e := hf (q, false) (List.mem_append_right _
          ((mem_zeroBandCells _ _ _).mpr ⟨q - cb, by omega, by
            rw [show cb + (q - cb) = q by omega]⟩))
        exact e.symm
      · rw [ite_eq_right hr, hz_def, testBit_bitWord _ dim q hq]
  let ac : Ctx := { c with vars := [("dim", (dim : ℂ)), ("n", (W : ℂ)), ("cb", (cb : ℂ))] ++
    c.vars }
  have hv : Vals ac dim W cb :=
    ⟨by simp [ac, Ctx.lookupVar], by simp [ac, Ctx.lookupVar], by simp [ac, Ctx.lookupVar]⟩
  let ac0 : Ctx := ac.withVar "base" ((0 : Nat) : ℂ)
  have hv0 : Vals ac0 dim W cb := by
    refine ⟨?_, ?_, ?_⟩ <;> show (ac.withVar "base" ((0 : Nat) : ℂ)).lookupVar _ = _ <;>
      rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]
    · exact hv.hdim
    · exact hv.hn
    · exact hv.hcb
  have hb0 : ac0.lookupVar "base" = ((0 : Nat) : ℂ) := lookupVar_withVar_shadows _ _ _
  let α : Nat → ℂ := fun i ↦ if i = enc dim W z a x then 1 else 0
  have hva : Vals (ampCtx ac0 α) dim W cb := ⟨hv0.hdim, hv0.hn, hv0.hcb⟩
  have hba : (ampCtx ac0 α).lookupVar "base" = ((0 : Nat) : ℂ) := hb0
  have hlook : (ampCtx ac0 α).lookupAmp "α" = α := funext (GEWordContract.ampCtx_amp ac0 α)
  have hblk : Block addB gDefs 0 ac0 dim (ConstAdders.addNoCarryComAt dim 0 W cb) :=
    block_of_placedRow HoareAddNoCarry.row gDefs 0 ac dim [("α", none)] rfl _
      (placed_block 0 dim W cb ac hv) 0 (by omega)
  unfold Block at hblk
  have hreq : SProp'.holds gDefs 0 (ampCtx ac0 α) HoareAddNoCarry.row.requires :=
    ⟨holds_le _ _ _ _ _ 2 W (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hva.hn) hW,
      holds_le _ _ _ _ _ (0 + 3*W) cb (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hba)
        (evalF_mul_nat _ _ _ _ _ 3 W (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hva.hn)))
        (valN_var _ _ _ _ _ hva.hcb) (by omega),
      holds_le _ _ _ _ _ (cb + (W-1)) dim (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hva.hcb)
        (valN_sub _ _ _ _ _ W 1 (valN_var _ _ _ _ _ hva.hn) (evalF_lit_any _ _ _ _) (by omega)))
        (valN_var _ _ _ _ _ hva.hdim) hfit⟩
  have hin : Ket.toVec gDefs 0 (ampCtx ac0 α) dim (fam inWP) = f_to_vec dim f := by
    have e := fam_singleP 0 dim W cb 0 (ampCtx ac0 α) hva hba (by omega) (by omega) hfit z a x
      hz ha hx false hlook
    simp only [Bool.false_eq_true, ite_false] at e
    rw [e, hword]
  set g := Nat.testBit (inWordP dim 0 W cb z a ((a + x) % 2 ^ W)) with hg
  have hout : Ket.toVec gDefs 0 (ampCtx ac0 α) dim (fam outWP) = f_to_vec dim g := by
    have e := fam_singleP 0 dim W cb 0 (ampCtx ac0 α) hva hba (by omega) (by omega) hfit z a x
      hz ha hx true hlook
    simp only [ite_true] at e
    rw [e]
    rfl
  have hA : addB.assumes = some { ket := fam inWP } := row_fieldsP.2.1
  have hE : addB.ensures = some { ket := fam outWP } := row_fieldsP.2.2
  have hpre : AssertionHolds gDefs 0 (ampCtx ac0 α) dim addB.assumes (outerOf dim f f) := by
    unfold AssertionHolds
    rw [hA]
    exact satisfiesKetStab_basis_of_agrees gDefs 0 dim _ (fam inWP) f f hin (fun _ _ _ ↦ rfl)
  have hpost := hblk α hreq _ hpre
  have hpost' : forgetRest dim (restWires dim (Ket.wires gDefs 0 (ampCtx ac0 α) (fam outWP)))
      (c_eval (ConstAdders.addNoCarryCom dim W cb) (outerOf dim f f)) =
      forgetRest dim (restWires dim (Ket.wires gDefs 0 (ampCtx ac0 α) (fam outWP)))
        (f_to_vec dim g * (f_to_vec dim g)ᴴ) := by
    have h' := hpost
    unfold postHolds at h'
    rw [hE] at h'
    rw [← hout]
    exact h'
  have hdis : ∀ p ∈ HoareAddNoCarry.dataCells W a ((a + x) % 2 ^ W),
      ∀ q ∈ restWires dim (Ket.wires gDefs 0 (ampCtx ac0 α) (fam outWP)), p.1 ≠ q := by
    intro p hp q hq
    have hp3 := HoareAddNoCarry.dataCells_bound W a _ p hp
    simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
    rw [fam_mem 0 dim W cb _ hva outWP _
      (fun z a b q ↦ (writer_memP 0 dim W cb 0 z a b _ hva hba (by omega) (by omega)
        hfit q).2)] at hq
    omega
  have houtput : ∀ p ∈ HoareAddNoCarry.dataCells W a ((a + x) % 2 ^ W), g p.1 = p.2 := by
    intro p hp
    have hp3 := HoareAddNoCarry.dataCells_bound W a _ p hp
    rw [hg, inWordP_bits _ _ _ _ _ _ _ _ (by omega), inLP, ite_eq_right (Nat.not_lt_zero _),
      Nat.zero_add, ite_eq_left hp3, Nat.sub_zero]
    simp only [HoareAddNoCarry.dataCells, HoareAddNoCarry.rail, List.mem_append, List.mem_map,
      List.mem_range] at hp
    rcases hp with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;>
      simp only [laneBit]
    · rw [ite_eq_left (by omega), show (3 * i + 0) / 3 = i by omega]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), show (3 * i + 1) / 3 = i by omega]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.zero_testBit]
  apply satCells_of_forgetRest _ _ hM (FormalRV.QParamSpec.BasisForget.restWires_lt _ _) hdis _
    (c_eval_psd_preserving _ _ (Matrix.posSemidef_self_mul_conjTranspose _))
  change satCells dim _ (forgetRest dim _ (c_eval (ConstAdders.addNoCarryCom dim W cb)
    (outerOf dim f f)))
  rw [hpost']
  exact satCells_forgetRest _ _ hdis _ (satCells_outerOf _ hM g g houtput houtput)

#verify_clean cells_of_row

end FormalRV.Audit.Gidney2025.HoareAddNoCarryRow

namespace FormalRV.Audit.Gidney2025.HoareAddNoCarry

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare

/-- the placed row at the lowered body, at every placement, from the callees' placed rows -/
theorem block (F dim n cb : Nat) (c : Ctx) (hn : c.lookupVar "n" = (n : ℂ))
    (hcb : c.lookupVar "cb" = (cb : ℂ)) (hd : c.lookupVar "dim" = (dim : ℂ)) :
    PlacedRow row ResourceProof.gDefs F c dim
      (fun off ↦ ConstAdders.addNoCarryComAt dim off n cb) :=
  HoareAddNoCarryRow.placed_block F dim n cb c ⟨hd, hn, hcb⟩

theorem parsed_call_contract (F G dim n cb : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hcb : c.lookupVar "cb" = (cb : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) (env : VarEnv) (aenv : ArrEnv) :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.gGadgets "gidneyAddNoCarry" = some d ∧
      row.unit = d.name ∧
      (∀ off, (FormalRV.QParam.elabAt ResourceProof.gGadgets aenv (G + 20) env
        (.call d.name [.lit n, .lit cb] .idM)).toBaseCom aenv dim env off =
          some (ConstAdders.addNoCarryComAt dim off n cb)) ∧
      PlacedRow row ResourceProof.gDefs F c dim
        (fun off ↦ ConstAdders.addNoCarryComAt dim off n cb) :=
  ⟨_, rfl, rfl, fun off ↦ MeasAdderShared.g_addNoCarry_lower dim off n cb G env env aenv,
    block F dim n cb c hn hcb hd⟩

#verify_clean block
#verify_clean parsed_call_contract

end FormalRV.Audit.Gidney2025.HoareAddNoCarry
