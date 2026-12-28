import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Swap.HoareSwapContracts
import FormalRV.QParamSpec.Hoare.Basis.BasisSupport
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.Audit.Semantic.Shared.FullState.Arithmetic.Swap
import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs

/-!
# Full-register swap row from the three cascade rows

This module proves the full-register Gidney2025 `accYSwapG` row (the spectator form of GE2021 and
CainXu2026) from the three parsed `cxCascade` rows alone. Each cascade row names every wire, so
polarization (`BlockAt.pair_of_linear_kets`) reads the row's exact action on every pair of machine
words (`cascade_pairAction`); no cascade body and no cascade locality is used. The swap's pair
action `swap_pairAction` is the composition of the three row actions, and `block` proves the parsed
row `swapRow` for its lowered body. `swap_frame` is the caller's cell reading of the row: the
swapped registers and any retained cells off both registers, from the parsed row alone.
-/

set_option autoImplicit false

namespace FormalRV.Audit.HoareSwapFullRow

open FormalRV.Audit.Shared
open scoped BigOperators Matrix
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Audit.Shared.WordContract
open Gidney2025.HoareCascadeContract (Geometry indices encode label mem_indices)
open FormalRV.Audit.Shared.FullState (swapParams swapBody)
open FormalRV.QParam FormalRV.QParam.GateLang
open FormalRV.QParamSpec.CallFrame
open Gidney2025.ResourceProof (gDefs)

qparmspec_def swapRow from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "accYSwapG"

/-! ### The cascade row's pair action, read from the row alone -/

/-- a cascade column's family vector, linear in its amplitude table -/
noncomputable def famKet (v : String → Nat) (t : Nat → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ v "dim")) (Fin 1) ℂ where
  toFun a := ∑ p ∈ indices v, a (encode v p) • f_to_vec (v "dim") (label v t p)
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, SemigroupAction.mul_smul, Finset.smul_sum,
      RingHom.id_apply]

theorem famKet_apply (v : String → Nat) (t : Nat → Nat) (a : Nat → ℂ) :
    famKet v t a = ∑ p ∈ indices v, a (encode v p) • f_to_vec (v "dim") (label v t p) := rfl

/-- the cascade row's context at one amplitude table -/
def ampContext (c : Ctx) (v : String → Nat) (a : Nat → ℂ) : Ctx :=
  { Gidney2025.HoareCascadeContract.context c v with amps := ("α", a) :: c.amps }

def preT (v : String → Nat) : Nat → Nat := fun x ↦ x >>> v "n"
def postT (v : String → Nat) : Nat → Nat :=
  fun x ↦ xorNN (v "n") (x >>> v "n") (x % 2 ^ v "n")

theorem cascade_rows (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    (a : Nat → ℂ) :
    BlockAt Gidney2025.SemanticProof.gCxCascReq gDefs
      (F + (v "n" + 1)) (ampContext c v a) (v "dim")
      (Gidney2025.HoareCascadeContract.command v) := by
  have hb := Gidney2025.HoareCascadeContract.block F c v
  unfold Block at hb
  rw [Gidney2025.SemanticProof.cc_binders] at hb
  exact hb a ((Gidney2025.HoareCascadeContract.geometry_iff _
    { c with amps := ("α", a) :: c.amps } v).mpr h)

theorem cascade_pairs (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    (a a' : Nat → ℂ) :
    c_eval (Gidney2025.HoareCascadeContract.command v)
      (famKet v (preT v) a * (famKet v (preT v) a')ᴴ) =
      famKet v (postT v) a * (famKet v (postT v) a')ᴴ := by
  have hin : ∀ b : Nat → ℂ, Ket.toVec gDefs (F + (v "n" + 1))
      (ampContext c v b) (v "dim") (Gidney2025.SemanticProof.ccFamily
        Gidney2025.SemanticProof.ccPreT) = famKet v (preT v) b := by
    intro b
    have he := Gidney2025.HoareCascadeContract.family_vector F
      { c with amps := ("α", b) :: c.amps } v h _ (preT v)
      (fun z x ↦ (Gidney2025.HoareCascadeContract.operand_values F _ v z x).2.1)
    rw [famKet_apply]
    refine he.trans (Finset.sum_congr rfl (fun p _ ↦ ?_))
    simp [Ctx.lookupAmp]
  have hout : ∀ b : Nat → ℂ, Ket.toVec gDefs (F + (v "n" + 1))
      (ampContext c v b) (v "dim") (Gidney2025.SemanticProof.ccFamily
        Gidney2025.SemanticProof.ccPostT) = famKet v (postT v) b := by
    intro b
    have he := Gidney2025.HoareCascadeContract.family_vector F
      { c with amps := ("α", b) :: c.amps } v h _ (postT v)
      (fun z x ↦ (Gidney2025.HoareCascadeContract.operand_values F _ v z x).2.2.1)
    rw [famKet_apply]
    refine he.trans (Finset.sum_congr rfl (fun p _ ↦ ?_))
    simp [Ctx.lookupAmp]
  have hrest : ∀ b : Nat → ℂ, restWires (v "dim") (Ket.wires gDefs
      (F + (v "n" + 1)) (ampContext c v b) (Gidney2025.SemanticProof.ccFamily
        Gidney2025.SemanticProof.ccPostT)) = [] := fun b ↦
    Gidney2025.HoareCascadeContract.names_all _ { c with amps := ("α", b) :: c.amps } v h _
  have hp := BlockAt.pair_of_linear_kets Gidney2025.SemanticProof.gCxCascReq
    gDefs (F + (v "n" + 1)) (v "dim") (ampContext c v)
    (Gidney2025.HoareCascadeContract.command v) _ _ []
    Gidney2025.SemanticProof.cc_assumes Gidney2025.SemanticProof.cc_ensures rfl rfl
    (famKet v (preT v)) (famKet v (postT v)) hin hout hrest (cascade_rows F c v h) a a'
  simpa only [forgetRest_nil] using hp

/-! ### Machine words are family members -/

/-- the family index of a machine word: the word itself as spectator, its control and target
registers as the packed operand -/
def keyOf (v : String → Nat) (w : Nat) : Gidney2025.HoareCascadeContract.Index :=
  (w, getRegSN w (v "cBase") (v "cStride") (v "n") +
    2 ^ v "n" * getRegSN w (v "tBase") (v "tStride") (v "n"))

theorem key_mem (v : String → Nat) (w : Nat) (hw : w < 2 ^ v "dim") :
    keyOf v w ∈ indices v :=
  (mem_indices v _).mpr ⟨hw, Gidney2025.HoareCascadeCells.packed_lt _ _ _
    (getRegSN_lt _ _ _ _) (getRegSN_lt _ _ _ _)⟩

theorem famKet_dirac (v : String → Nat) (t : Nat → Nat) (w : Nat) (hw : w < 2 ^ v "dim") :
    famKet v t (Gidney2025.HoareCascadeCells.dirac v (keyOf v w)) =
      f_to_vec (v "dim") (label v t (keyOf v w)) :=
  Gidney2025.HoareCascadeCells.dirac_sum v _ (key_mem v w hw) _

theorem key_values (v : String → Nat) (w : Nat) :
    (keyOf v w).2 % 2 ^ v "n" = getRegSN w (v "cBase") (v "cStride") (v "n") ∧
      (keyOf v w).2 >>> v "n" = getRegSN w (v "tBase") (v "tStride") (v "n") :=
  Gidney2025.HoareCascadeCells.packed_values _ _ _ (getRegSN_lt _ _ _ _)

theorem label_pre (v : String → Nat) (h : Geometry v) (w : Nat) :
    f_to_vec (v "dim") (label v (preT v) (keyOf v w)) = word (v "dim") w := by
  unfold word
  apply f_to_vec_congr
  intro q hq
  by_cases hc : ∃ i < v "n", q = v "cBase" + v "cStride" * i
  · obtain ⟨i, hi, rfl⟩ := hc
    rw [Gidney2025.HoareCascadeCells.label_control v h _ _ i hi, (key_values v w).1,
      testBit_getRegSN, decide_eq_true hi, Bool.true_and]
  · by_cases ht : ∃ i < v "n", q = v "tBase" + v "tStride" * i
    · obtain ⟨i, hi, rfl⟩ := ht
      rw [Gidney2025.HoareCascadeCells.label_target v h _ _ i hi]
      change ((keyOf v w).2 >>> v "n").testBit i = _
      rw [(key_values v w).2, testBit_getRegSN, decide_eq_true hi, Bool.true_and]
    · rw [Gidney2025.HoareCascadeCells.label_spect v _ _ q hq (fun i hi he ↦ hc ⟨i, hi, he⟩)
        (fun i hi he ↦ ht ⟨i, hi, he⟩)]
      rfl

/-- the cascade's word map -/
def cascadeWord (v : String → Nat) (w : Nat) : Nat :=
  xorRegSN w (v "tBase") (v "tStride") (v "n") (getRegSN w (v "cBase") (v "cStride") (v "n"))

theorem label_post (v : String → Nat) (h : Geometry v) (w : Nat) :
    f_to_vec (v "dim") (label v (postT v) (keyOf v w)) = word (v "dim") (cascadeWord v w) := by
  unfold word cascadeWord
  apply f_to_vec_congr
  intro q hq
  by_cases hc : ∃ i < v "n", q = v "cBase" + v "cStride" * i
  · obtain ⟨i, hi, rfl⟩ := hc
    rw [Gidney2025.HoareCascadeCells.label_control v h _ _ i hi, (key_values v w).1,
      testBit_getRegSN, decide_eq_true hi, Bool.true_and,
      xorRegSN_off h.target_stride (fun j hj he ↦ h.separated i j hi hj he)]
  · by_cases ht : ∃ i < v "n", q = v "tBase" + v "tStride" * i
    · obtain ⟨i, hi, rfl⟩ := ht
      rw [Gidney2025.HoareCascadeCells.label_target v h _ _ i hi]
      change (xorNN (v "n") ((keyOf v w).2 >>> v "n") ((keyOf v w).2 % 2 ^ v "n")).testBit i = _
      rw [(key_values v w).1, (key_values v w).2, testBit_xorNN _ _ _ _ hi,
        xorRegSN_at h.target_stride hi, testBit_getRegSN, testBit_getRegSN,
        decide_eq_true hi, Bool.true_and, Bool.true_and]
    · rw [Gidney2025.HoareCascadeCells.label_spect v _ _ q hq (fun i hi he ↦ hc ⟨i, hi, he⟩)
        (fun i hi he ↦ ht ⟨i, hi, he⟩),
        xorRegSN_off h.target_stride (fun i hi he ↦ ht ⟨i, hi, he⟩)]
      rfl

/-- The pair action of the lowered cascade, read from the parsed cascade row alone. -/
theorem cascade_pairAction (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v) :
    PairAction (Gidney2025.HoareCascadeContract.command v) id
      (fun w ↦ word (v "dim") (cascadeWord v w)) := by
  intro w w' hw hw'
  have hp := cascade_pairs F c v h (Gidney2025.HoareCascadeCells.dirac v (keyOf v w))
    (Gidney2025.HoareCascadeCells.dirac v (keyOf v w'))
  rw [famKet_dirac v _ w hw, famKet_dirac v _ w' hw', famKet_dirac v _ w hw,
    famKet_dirac v _ w' hw', label_pre v h, label_pre v h, label_post v h,
    label_post v h] at hp
  exact hp

theorem cascadeWord_lt (v : String → Nat) (h : Geometry v) (w : Nat)
    (hw : w < 2 ^ v "dim") : cascadeWord v w < 2 ^ v "dim" :=
  xorRegSN_lt h.target_stride hw (fun i hi ↦ h.target_fit i hi)

/-! ### Three cascade rows are the swap -/

open HoareSwapContracts (forward reverse reverse_geometry)

/-- The pair action of the lowered swap body, composed from the three cascade rows. -/
theorem swap_pairAction (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry (forward v)) :
    PairAction (HoareSwapContracts.command v) id (fun w ↦ word (v "dim")
      (FullState.swapRegSN w (v "aBase") (v "aStride") (v "yBase") (v "yStride")
        (v "bits"))) := by
  have hr := reverse_geometry v h
  have p1 := cascade_pairAction F c (forward v) h
  have p2 := cascade_pairAction F c (reverse v) hr
  have h23 := PairAction.seq (inp₂ := id) (cascadeWord (reverse v)) p2 p1
    (fun z hz ↦ cascadeWord_lt (reverse v) hr z hz)
  have h123 := PairAction.seq (inp₂ := id) (cascadeWord (forward v)) p1 h23
    (fun z hz ↦ cascadeWord_lt (forward v) h z hz)
  refine h123.congr (fun z _ ↦ ?_)
  congr 1
  exact FormalRV.Audit.Shared.FullState.swap_word h.control_stride h.target_stride h.separated z

/-! ### The new parsed row -/

def swapE : SExpr := .app "swapRegS"
  [.var "z", .var "aBase", .var "aStride", .var "yBase", .var "yStride", .var "bits"]

theorem row_binders : swapRow.binders = [("α", none)] := rfl
theorem row_assumes : swapRow.assumes = some { ket := fullKet (.var "z") } := rfl
theorem row_ensures : swapRow.ensures = some { ket := fullKet swapE } := rfl
theorem row_requires : swapRow.requires = HoareSwapContracts.gidneySwapRow.requires := rfl

theorem bit_lookup : gDefs.find? (fun p => p.1 == "bit") =
    some ("bit", { params := ["e", "k"], body := bitBodyW }) := rfl
theorem getRegS_lookup : gDefs.find? (fun p => p.1 == "getRegS") =
    some ("getRegS", { params := ["z", "base", "stride", "n"], body := getRegSBody }) := rfl
theorem xorRegS_lookup : gDefs.find? (fun p => p.1 == "xorRegS") =
    some ("xorRegS", { params := ["z", "base", "stride", "n", "v"], body := xorRegSBody }) := rfl
theorem swapRegS_lookup : gDefs.find? (fun p => p.1 == "swapRegS") =
    some ("swapRegS", { params := swapParams, body := swapBody }) := rfl

theorem row_is_parsed : swapRow = HoareSwapContracts.gidneySwapRow := rfl

/-- the `swapRegS` define body evaluates to the swap word, in any define table carrying the
three strided defines -/
theorem swapBody_value (de : DefEnv)
    (hbit : de.find? (fun p => p.1 == "bit") =
      some ("bit", { params := ["e", "k"], body := bitBodyW }))
    (hget : de.find? (fun p => p.1 == "getRegS") =
      some ("getRegS", { params := ["z", "base", "stride", "n"], body := getRegSBody }))
    (hxor : de.find? (fun p => p.1 == "xorRegS") =
      some ("xorRegS", { params := ["z", "base", "stride", "n", "v"], body := xorRegSBody }))
    (F : Nat) (c' : Ctx) {z aB aS yB yS n : Nat}
    (hz : c'.lookupVar "z" = (z : ℂ)) (haB : c'.lookupVar "aBase" = (aB : ℂ))
    (haS : c'.lookupVar "aStride" = (aS : ℂ)) (hyB : c'.lookupVar "yBase" = (yB : ℂ))
    (hyS : c'.lookupVar "yStride" = (yS : ℂ)) (hn : c'.lookupVar "n" = (n : ℂ)) :
    SExpr.evalF de (F + 4) c' FormalRV.Audit.Shared.FullState.swapBody =
      (FormalRV.Audit.Shared.FullState.swapRegSN z aB aS yB yS n : ℂ) := by
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var de fu c' s x h
  have gA := fun fu ↦ getRegS_value de hbit hget fu c' _ _ _ _
    z aB aS n (v _ _ hz _) (v _ _ haB _) (v _ _ haS _) (v _ _ hn _)
  have gY := fun fu ↦ getRegS_value de hbit hget fu c' _ _ _ _
    z yB yS n (v _ _ hz _) (v _ _ hyB _) (v _ _ hyS _) (v _ _ hn _)
  have inner := xorRegS_value de hbit hxor (F + 1) c' _ _ _ _ _
    z aB aS n _ (v _ _ hz _) (v _ _ haB _) (v _ _ haS _) (v _ _ hn _)
    (valN_xor _ _ _ _ _ _ _ (gA F) (gY F))
  exact xorRegS_value de hbit hxor (F + 2) c' _ _ _ _ _
    _ yB yS n _ inner (v _ _ hyB _) (v _ _ hyS _) (v _ _ hn _)
    (valN_xor _ _ _ _ _ _ _ (gA (F + 1)) (gY (F + 1)))

theorem swapE_value (F : Nat) (c : Ctx) (v : String → Nat) (a : Nat → ℂ) (z : Nat) :
    SExpr.evalF gDefs (F + 5)
      ((ampCtx (HoareSwapContracts.context c v) a).withVar "z" (z : ℂ)) swapE =
      (FullState.swapRegSN z (v "aBase") (v "aStride") (v "yBase") (v "yStride")
        (v "bits") : ℂ) := by
  rw [swapE, evalF_app_any gDefs (F + 4) _ "swapRegS" "swapRegS" _ _ swapRegS_lookup]
  apply swapBody_value gDefs bit_lookup getRegS_lookup xorRegS_lookup <;>
    simp [Ctx.lookupVar, Ctx.withVar, swapParams, ampCtx, evalF_var_any,
      HoareSwapContracts.context]

theorem z_value (F : Nat) (c : Ctx) (v : String → Nat) (a : Nat → ℂ) (z : Nat) :
    SExpr.evalF gDefs (F + 5)
      ((ampCtx (HoareSwapContracts.context c v) a).withVar "z" (z : ℂ)) (.var "z") =
      ((id z : Nat) : ℂ) := by
  simp [Ctx.lookupVar, Ctx.withVar, evalF_var_any]

/-- The unchanged swap `requires` is exactly the forward cascade geometry. -/
theorem requires_of_geometry (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Geometry (forward v)) :
    SProp'.holds de F (HoareSwapContracts.context c v)
      HoareSwapContracts.gidneySwapRow.requires := by
  unfold HoareSwapContracts.gidneySwapRow
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
    evalF_add_any, evalF_mul_any, HoareSwapContracts.context, Ctx.withVar, Ctx.lookupVar,
    List.cons_append, List.nil_append, List.find?_cons, String.reduceBEq,
    Option.map_some, Option.getD_some, ← Nat.cast_mul, ← Nat.cast_add,
    toI_natCast, toN_natCast]
  exact ⟨by exact_mod_cast h.control_stride, by exact_mod_cast h.target_stride,
    fun i hi ↦ ⟨by exact_mod_cast h.control_fit i hi, by exact_mod_cast h.target_fit i hi⟩,
    fun i hi k hk ↦ by exact_mod_cast h.separated i k hi hk⟩

/-- The approved full-register `accYSwapG` row holds for its lowered body, at every
admitted amplitude table. -/
theorem block (F : Nat) (c : Ctx) (v : String → Nat) :
    Block swapRow gDefs (F + 5) (HoareSwapContracts.context c v) (v "dim")
      (HoareSwapContracts.command v) := by
  apply block_of_pairAction swapRow gDefs (F + 5) (v "dim")
    (HoareSwapContracts.context c v) _ (.var "z") swapE id
    (fun z ↦ FormalRV.Audit.Shared.FullState.swapRegSN z (v "aBase") (v "aStride") (v "yBase")
      (v "yStride") (v "bits")) row_binders row_assumes row_ensures
    (by simp [HoareSwapContracts.context, Ctx.lookupVar]) (z_value F c v) (swapE_value F c v)
  intro a hreq
  rw [row_requires] at hreq
  have G := HoareSwapContracts.geometry_of_requires gDefs (F + 5)
    { c with amps := ("α", a) :: c.amps } v hreq
  exact swap_pairAction F c v G

/-- The row binds to the actual parsed gadget at every evaluated call. -/
theorem parsed_call (F G : Nat) (c : Ctx) (v : String → Nat)
    (aenv : ArrEnv)
    (env : VarEnv) :
    ∃ d, GadgetEnv.find Gidney2025.ResourceProof.gGadgets "accYSwapG" = some d ∧
      swapRow.unit = d.name ∧ ∃ C : BaseCom (v "dim"),
      (elabAt Gidney2025.ResourceProof.gGadgets aenv (G + 6) env
        (HoareSwapContracts.call v)).toBaseCom aenv (v "dim") env 0 = some C ∧
      Block swapRow gDefs (F + 5) (HoareSwapContracts.context c v) (v "dim") C :=
  ⟨_, rfl, rfl, _, HoareSwapContracts.gidney_lower G v aenv env, block F c v⟩

/-- The swap's word action, read from the parsed row alone (the caller-side reading). -/
theorem row_pairAction (F : Nat) (c : Ctx) (v : String → Nat) (C : BaseCom (v "dim"))
    (h : Geometry (forward v))
    (hrow : Block swapRow gDefs (F + 5) (HoareSwapContracts.context c v) (v "dim") C) :
    PairAction C id (fun w ↦ word (v "dim")
      (FullState.swapRegSN w (v "aBase") (v "aStride") (v "yBase") (v "yStride")
        (v "bits"))) := by
  apply pairAction_of_block swapRow gDefs (F + 5) (v "dim")
    (HoareSwapContracts.context c v) C (.var "z") swapE id _ row_binders row_assumes
    row_ensures (by simp [HoareSwapContracts.context, Ctx.lookupVar]) (z_value F c v)
    (swapE_value F c v) _ hrow
  intro a
  rw [row_requires]
  exact requires_of_geometry gDefs (F + 5) { c with amps := ("α", a) :: c.amps } v h

/-! ### The caller's cell reading of the row -/

/-- A word action read from a full-register row gives a cell triple. -/
theorem triple_of_pairAction {dim : Nat} (C : BaseCom dim) (T : Nat → Nat)
    (hC : WordContract.PairAction C id (fun w ↦ FormalRV.Audit.Shared.WordContract.word dim (T w)))
    (L M : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim)
    (hT : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      ∀ p ∈ M, (T (bitWord f dim)).testBit p.1 = p.2) :
    Triple (satCells dim L) C (satCells dim M) := by
  apply triple_of_basis_support C L M hL
  intro f hf
  have hw : f_to_vec dim f = FormalRV.Audit.Shared.WordContract.word dim (bitWord f dim) := by
    unfold FormalRV.Audit.Shared.WordContract.word
    exact f_to_vec_congr dim _ _ (fun q hq ↦ (testBit_bitWord f dim q hq).symm)
  have hp : c_eval C (FormalRV.Audit.Shared.WordContract.word dim (bitWord f dim) *
      (FormalRV.Audit.Shared.WordContract.word dim (bitWord f dim))ᴴ) =
      FormalRV.Audit.Shared.WordContract.word dim (T (bitWord f dim)) *
        (FormalRV.Audit.Shared.WordContract.word dim (T (bitWord f dim)))ᴴ :=
    hC _ _ (bitWord_lt _ _) (bitWord_lt _ _)
  change satCells dim M (c_eval C (f_to_vec dim f * (f_to_vec dim f)ᴴ))
  rw [hw, hp]
  exact satCells_outerOf M hM _ _ (hT f hf) (hT f hf)

def swapAvoid (v : String → Nat) (q : Nat) : Prop :=
  (∀ i < v "bits", q ≠ v "aBase" + v "aStride" * i) ∧
    (∀ i < v "bits", q ≠ v "yBase" + v "yStride" * i)

theorem swap_testBit (v : String → Nat) (h : Geometry (forward v)) (w : Nat) :
    (∀ i < v "bits", (FullState.swapRegSN w (v "aBase") (v "aStride") (v "yBase")
      (v "yStride") (v "bits")).testBit (v "aBase" + v "aStride" * i) =
        w.testBit (v "yBase" + v "yStride" * i)) ∧
    (∀ i < v "bits", (FullState.swapRegSN w (v "aBase") (v "aStride") (v "yBase")
      (v "yStride") (v "bits")).testBit (v "yBase" + v "yStride" * i) =
        w.testBit (v "aBase" + v "aStride" * i)) ∧
    (∀ q, swapAvoid v q → (FormalRV.Audit.Shared.FullState.swapRegSN w (v "aBase") (v "aStride")
      (v "yBase") (v "yStride") (v "bits")).testBit q = w.testBit q) := by
  have haS : 0 < v "aStride" := h.control_stride
  have hyS : 0 < v "yStride" := h.target_stride
  have hsep : ∀ i j, i < v "bits" → j < v "bits" →
      v "aBase" + v "aStride" * i ≠ v "yBase" + v "yStride" * j := h.separated
  unfold FormalRV.Audit.Shared.FullState.swapRegSN
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [FormalRV.Audit.Shared.WordContract.xorRegSN_off hyS (fun j hj he ↦ hsep i j hi hj he),
      WordContract.xorRegSN_at haS hi, FormalRV.Audit.Shared.WordContract.testBit_natXor,
      WordContract.testBit_getRegSN, FormalRV.Audit.Shared.WordContract.testBit_getRegSN,
      decide_eq_true hi, Bool.true_and, Bool.true_and]
    cases w.testBit (v "aBase" + v "aStride" * i) <;>
      cases w.testBit (v "yBase" + v "yStride" * i) <;> rfl
  · intro i hi
    rw [FormalRV.Audit.Shared.WordContract.xorRegSN_at hyS hi,
      FormalRV.Audit.Shared.WordContract.xorRegSN_off haS (fun j hj he ↦ hsep j i hj hi he.symm),
      WordContract.testBit_natXor, FormalRV.Audit.Shared.WordContract.testBit_getRegSN,
      WordContract.testBit_getRegSN, decide_eq_true hi, Bool.true_and, Bool.true_and]
    cases w.testBit (v "aBase" + v "aStride" * i) <;>
      cases w.testBit (v "yBase" + v "yStride" * i) <;> rfl
  · intro q hq
    rw [WordContract.xorRegSN_off hyS hq.2, WordContract.xorRegSN_off haS hq.1]

theorem swap_frame (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry (forward v))
    (C : BaseCom (v "dim"))
    (hrow : Block swapRow gDefs (F + 5) (HoareSwapContracts.context c v) (v "dim") C)
    (r b : Nat) (R : List (Nat × Bool)) (hR : ∀ p ∈ R, p.1 < v "dim")
    (hRa : ∀ p ∈ R, swapAvoid v p.1) :
    Triple (satCells (v "dim") (Gidney2025.HoareCascadeCells.cells (forward v) r b ++ R)) C
      (satCells (v "dim") (Gidney2025.HoareCascadeCells.cells (forward v) b r ++ R)) := by
  have fit (a b : Nat) :
      ∀ p ∈ Gidney2025.HoareCascadeCells.cells (forward v) a b ++ R, p.1 < v "dim" := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Gidney2025.HoareCascadeCells.cells_fit (forward v) h a b p hp
    · exact hR p hp
  apply triple_of_pairAction C _ (row_pairAction F c v C h hrow) _ _
    (fit r b) (fit b r)
  intro f hf p hp
  have hs := swap_testBit v h (bitWord f (v "dim"))
  have hbit (q : Nat) (hq : q < v "dim") : (bitWord f (v "dim")).testBit q = f q :=
    testBit_bitWord f (v "dim") q hq
  have ha (i : Nat) (hi : i < v "bits") : f (v "aBase" + v "aStride" * i) = r.testBit i :=
    hf _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
  have hy (i : Nat) (hi : i < v "bits") : f (v "yBase" + v "yStride" * i) = b.testBit i :=
    hf _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi : i < v "bits" := List.mem_range.mp hi
      change (FullState.swapRegSN _ _ _ _ _ _).testBit (v "aBase" + v "aStride" * i) =
        b.testBit i
      rw [hs.1 i hi, hbit (v "yBase" + v "yStride" * i) (h.target_fit i hi), hy i hi]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi : i < v "bits" := List.mem_range.mp hi
      change (FullState.swapRegSN _ _ _ _ _ _).testBit (v "yBase" + v "yStride" * i) =
        r.testBit i
      rw [hs.2.1 i hi, hbit (v "aBase" + v "aStride" * i) (h.control_fit i hi), ha i hi]
  · rw [hs.2.2 p.1 (hRa p hp), hbit _ (hR p hp)]
    exact hf p (List.mem_append_right _ hp)

#verify_clean cascade_pairs
#verify_clean label_pre
#verify_clean label_post
#verify_clean cascade_pairAction
#verify_clean swap_pairAction
#verify_clean swapBody_value
#verify_clean swapE_value
#verify_clean requires_of_geometry
#verify_clean block
#verify_clean parsed_call
#verify_clean row_pairAction
#verify_clean row_is_parsed
#verify_clean triple_of_pairAction
#verify_clean swap_testBit
#verify_clean swap_frame

end FormalRV.Audit.HoareSwapFullRow
