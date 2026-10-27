/-
  FormalRV.QParamSpec.SpecTripleSeqBasisWriter —
  ★★★★★★★★ **THE SEQUENCE RULE FOR A BASIS-WRITER MIDDLE — the rule the corpus actually needs.**

  ── ⚠⚠⚠ WHY `weakenPost` + `seqBlind` CHAINS NOTHING IN `Shor.prog` ────────
  `SpecTriple.seqBlind` (`QParamCompose.lean`) requires the MIDDLE assertion to be a non-writer
  (`hket : Assertion.asWriter m = none`), because only then is `h1` a `forgetRest` EQUATION that can
  be fed to `h2`.  Every arithmetic gadget's `ensures` in the corpus is a BASIS WRITER
  (`|majWord …⟩_q[…] ⊗ …`), so `seqBlind` is inapplicable to every adjacent pair, and the rule of
  consequence cannot help: on the writer arm `h1` is only a SUPPORT fact
  (`P ρ Pᴴ = ρ`), satisfied by `ρ = 0` — it pins nothing on the wires the writer does not name, and
  `h2` is proved on ONE state (`pureOf (basisOf mid (fun _ => false))`, unnamed wires all `0`).

  ── WHAT THIS FILE PROVES ──────────────────────────────────────────────────
  The honest rule.  If
    • the middle assertion is a basis writer `wmid` whose cells are in range,
    • the second block's `ensures` is a basis writer `wpost` naming ONLY wires `wmid` names, and
    • the second circuit is a PAIR channel `(κ, π)` (`c_eval C2 |f⟩⟨g| = κ f g • |π f⟩⟨π g|`, with
      `κ f f = 1`) whose action on the named wires depends only on the named wires,
  then `{pre} C1 ⨾ C2 {wpost}` follows from `{pre} C1 {wmid}` and `{wmid} C2 {wpost}`.

  ★ THE ARGUMENT, in one paragraph.  Expand `ρmid := c_eval C1 ρin` in the basis pairs
  `|f_i⟩⟨f_j|`.  `h1` says every pair with a non-zero coefficient has BOTH labels agreeing with
  `wmid`'s cells.  `C2` sends such a pair to `κ • |π f_i⟩⟨π f_j|`; both labels then agree with
  `π g0` (`g0 := basisOf wmid …`) on `wmid`'s wires; `h2` says `π g0` meets every cell of `wpost`;
  those cells lie on `wmid`'s wires — so every surviving pair is fixed by `wpost`'s projector.
  Nothing about the UNNAMED wires is ever used, which is exactly why the side condition
  `hpostIn` is needed and is the delete-the-hypothesis control of §7.

  ── SCOPE ──────────────────────────────────────────────────────────────────
  Pair channels cover every `Gate` tree (`gateCom`), every phase layer, and every `.cif` measurement
  (`CircPairRail.cif_pair_channel`) — every C2 the arithmetic lanes lower to.  A C2 that RESETS an
  unnamed wire is the `seqBlind` shape, not this one.
-/
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.Triple.SpecTripleConseq

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.SeqBasisWriter

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf outerOf_self outerOf_self_ne_zero
  f_to_vec_unit conj_outerOf_of_basisAction)
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework.BaseCom (c_eval c_eval_smul c_eval_finset_sum)
open Matrix

/-! ## §1  THE BASIS EXPANSION OF A DENSITY MATRIX -/

/-- the `i`-th basis assignment: `f_to_vec dim (labelOf dim i) = basis_vector (2^dim) i`. -/
noncomputable def labelOf (dim : Nat) (i : Fin (2 ^ dim)) : BasisFn := nat_to_funbool dim i.val

theorem f_to_vec_labelOf (dim : Nat) (i : Fin (2 ^ dim)) :
    f_to_vec dim (labelOf dim i) = basis_vector (2 ^ dim) i.val := by
  unfold f_to_vec labelOf
  rw [funbool_to_nat_nat_to_funbool dim i.val i.isLt]

theorem outerOf_labelOf_apply (dim : Nat) (i j a b : Fin (2 ^ dim)) :
    outerOf dim (labelOf dim i) (labelOf dim j) a b = if a = i ∧ b = j then 1 else 0 := by
  simp only [outerOf, f_to_vec_labelOf, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, basis_vector_apply, Fin.val_eq_val]
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb]

theorem sum_outerOf_labelOf_apply (dim : Nat) (coef : Fin (2 ^ dim) → Fin (2 ^ dim) → ℂ)
    (a b : Fin (2 ^ dim)) :
    (∑ i, ∑ j, coef i j • outerOf dim (labelOf dim i) (labelOf dim j)) a b = coef a b := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, outerOf_labelOf_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, ite_and]
  simp

/-- ★ **EVERY MATRIX IS A SUM OF BASIS PAIRS** with its own entries as coefficients. -/
theorem expand_outerOf (dim : Nat) (ρ : DensityMat dim) :
    ρ = ∑ i, ∑ j, ρ i j • outerOf dim (labelOf dim i) (labelOf dim j) := by
  ext a b
  rw [sum_outerOf_labelOf_apply]

/-- two labels agreeing on every wire below `dim` are the SAME label. -/
theorem labelOf_inj (dim : Nat) (i j : Fin (2 ^ dim))
    (h : ∀ q, q < dim → labelOf dim i q = labelOf dim j q) : i = j := by
  apply Fin.ext
  have h1 := funbool_to_nat_congr dim (labelOf dim i) (labelOf dim j) h
  unfold labelOf at h1
  rw [funbool_to_nat_nat_to_funbool dim i.val i.isLt,
    funbool_to_nat_nat_to_funbool dim j.val j.isLt] at h1
  exact h1

/-! ## §2  A BASIS WRITER'S PROJECTOR IS THE PRODUCT OF ITS CELL PROJECTORS -/

/-- the projector onto a list of cells. -/
noncomputable def cellsProj (dim : Nat) (L : List (Nat × Bool)) : Square dim :=
  (L.map (fun p => BaseUCom.proj p.1 dim p.2)).prod

/-- `1` when an assignment meets every cell, `0` otherwise. -/
noncomputable def cellsInd (L : List (Nat × Bool)) (f : BasisFn) : ℂ :=
  if L.all (fun p => f p.1 == p.2) then 1 else 0

theorem cellsInd_eq_one_iff (L : List (Nat × Bool)) (f : BasisFn) :
    cellsInd L f = 1 ↔ ∀ p ∈ L, f p.1 = p.2 := by
  unfold cellsInd
  by_cases h : L.all (fun p => f p.1 == p.2)
  · simp only [h, if_true, true_iff]
    intro p hp
    have := List.all_eq_true.mp h p hp
    exact beq_iff_eq.mp this
  · simp only [h, Bool.false_eq_true, if_false, zero_ne_one, false_iff]
    intro hall
    apply h
    exact List.all_eq_true.mpr (fun p hp => beq_iff_eq.mpr (hall p hp))

theorem cellsInd_eq_zero_of_ne_one (L : List (Nat × Bool)) (f : BasisFn)
    (h : cellsInd L f ≠ 1) : cellsInd L f = 0 := by
  unfold cellsInd at h ⊢
  by_cases hb : L.all (fun p => f p.1 == p.2)
  · exact absurd (by simp [hb]) h
  · simp [hb]

theorem star_cellsInd (L : List (Nat × Bool)) (f : BasisFn) :
    star (cellsInd L f) = cellsInd L f := by
  unfold cellsInd
  split <;> simp

theorem cellsProj_nil (dim : Nat) : cellsProj dim [] = 1 := rfl

theorem cellsProj_cons (dim : Nat) (p : Nat × Bool) (L : List (Nat × Bool)) :
    cellsProj dim (p :: L) = BaseUCom.proj p.1 dim p.2 * cellsProj dim L := by
  simp [cellsProj, List.map_cons, List.prod_cons]

theorem cellsProj_append (dim : Nat) (L M : List (Nat × Bool)) :
    cellsProj dim (L ++ M) = cellsProj dim L * cellsProj dim M := by
  simp [cellsProj, List.map_append, List.prod_append]

/-- ★ **A CELL PROJECTOR SCALES A BASIS VECTOR BY ITS INDICATOR.** -/
theorem cellsProj_mul_f_to_vec (dim : Nat) :
    ∀ (L : List (Nat × Bool)), (∀ p ∈ L, p.1 < dim) → ∀ (f : BasisFn),
      cellsProj dim L * f_to_vec dim f = cellsInd L f • f_to_vec dim f
  | [], _, f => by
      rw [cellsProj_nil, Matrix.one_mul]
      simp [cellsInd]
  | p :: L, h, f => by
      rw [cellsProj_cons, Matrix.mul_assoc,
        cellsProj_mul_f_to_vec dim L (fun q hq => h q (List.mem_cons_of_mem p hq)) f,
        Matrix.mul_smul, f_to_vec_proj dim p.1 (h p (List.mem_cons_self ..)) p.2 f, smul_smul]
      congr 1
      unfold cellsInd
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]
      by_cases h1 : f p.1 = p.2 <;> by_cases h2 : L.all (fun q => f q.1 == q.2) = true <;>
        simp [h1, h2]

/-- ★★ `Writer.proj` of a basis writer IS `cellsProj` of its cells — the two unfold to the same
    fold, `proj` being `pad_u … (bool_to_matrix …)` by definition. -/
theorem writerProj_eq_cellsProj (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    ∀ (w : Writer), isBasisWriter w = true →
      Writer.proj de fuel c dim w = cellsProj dim (writerCells de fuel c w)
  | .ketE e b, _ => by
      simp only [Writer.proj, bandProj_eq_padBand, padBand_eq_prod, padFactors, cellsProj,
        writerCells, List.map_map]
      rfl
  | .ketConst bit b, _ => by
      simp only [Writer.proj, bandProj_eq_padBand, padBand_eq_prod, padFactors, cellsProj,
        writerCells, List.map_map]
      rfl
  | .tensor l r, hb => by
      simp only [isBasisWriter, Bool.and_eq_true] at hb
      simp only [Writer.proj, writerCells, cellsProj_append,
        writerProj_eq_cellsProj de fuel c dim l hb.1, writerProj_eq_cellsProj de fuel c dim r hb.2]
  | .ketPlus _, hb => by simp [isBasisWriter] at hb
  | .ketMinus _, hb => by simp [isBasisWriter] at hb

/-- the wires of a basis writer are the first components of its cells. -/
theorem writerCells_map_fst (de : DefEnv) (fuel : Nat) (c : Ctx) :
    ∀ (w : Writer), isBasisWriter w = true →
      (writerCells de fuel c w).map Prod.fst = Writer.wires de fuel c w
  | .ketE e b, _ => by
      simp only [writerCells, Writer.wires, List.map_map]
      have : (Prod.fst ∘ fun p : Nat × Nat =>
          (p.1, Nat.testBit (toN (SExpr.evalF de fuel c e)) p.2)) = Prod.fst := by
        funext p; rfl
      rw [this, List.zipIdx_map_fst]
  | .ketConst bit b, _ => by
      simp only [writerCells, Writer.wires, List.map_map]
      have : (Prod.fst ∘ fun p : Nat × Nat => (p.1, bit)) = Prod.fst := by
        funext p; rfl
      rw [this, List.zipIdx_map_fst]
  | .tensor l r, hb => by
      simp only [isBasisWriter, Bool.and_eq_true] at hb
      simp only [writerCells, Writer.wires, List.map_append,
        writerCells_map_fst de fuel c l hb.1, writerCells_map_fst de fuel c r hb.2]
  | .ketPlus _, hb => by simp [isBasisWriter] at hb
  | .ketMinus _, hb => by simp [isBasisWriter] at hb


/-! ## §3  THE ASSIGNMENT A BASIS WRITER WRITES AGREES WITH ANY ASSIGNMENT MEETING ITS CELLS

`basisOf` is the fold of `setAt` over the cells; on the named wires it reads back the cell bit,
which any `f` meeting the cells also carries.  Off the named wires nothing is claimed. -/

/-- a fold of `setAt` over cells `f` meets reads `f` on the named wires and the seed elsewhere. -/
theorem foldl_setAt_cells (f : BasisFn) :
    ∀ (L : List (Nat × Bool)) (g : BasisFn), (∀ p ∈ L, f p.1 = p.2) → ∀ q,
      (L.foldl (fun g p => setAt g p.1 p.2) g) q = if q ∈ L.map Prod.fst then f q else g q
  | [], g, _, q => by simp
  | p :: L, g, h, q => by
      rw [List.foldl_cons,
        foldl_setAt_cells f L (setAt g p.1 p.2) (fun r hr => h r (List.mem_cons_of_mem p hr)) q]
      simp only [List.map_cons, List.mem_cons]
      by_cases hq : q ∈ L.map Prod.fst
      · simp [hq]
      · by_cases hqp : q = p.1
        · subst hqp
          simp [hq, setAt, h p (List.mem_cons_self ..)]
        · simp [hq, hqp, setAt]

/-- folding over `zipIdx` while reading only the first component is folding over the list. -/
theorem foldl_zipIdx_fst {β : Type} (F : β → Nat → β) (ws : List Nat) (init : β) :
    ws.zipIdx.foldl (fun g p => F g p.1) init = ws.foldl F init := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 ws]
  rw [List.foldl_map]

/-- `basisOf` IS the `setAt` fold over the writer's cells. -/
theorem basisOf_eq_foldl (de : DefEnv) (fuel : Nat) (c : Ctx) :
    ∀ (w : Writer), isBasisWriter w = true → ∀ (f0 : BasisFn),
      basisOf de fuel c w f0 = (writerCells de fuel c w).foldl (fun g p => setAt g p.1 p.2) f0
  | .ketE e b, _, f0 => by
      simp only [basisOf, writeBits, writerCells, List.foldl_map]
  | .ketConst bit b, _, f0 => by
      simp only [basisOf, writerCells, List.foldl_map]
      exact (foldl_zipIdx_fst (fun g w => setAt g w bit) (Band.wires de fuel c b) f0).symm
  | .tensor l r, hb, f0 => by
      simp only [isBasisWriter, Bool.and_eq_true] at hb
      simp only [basisOf, writerCells, List.foldl_append,
        basisOf_eq_foldl de fuel c l hb.1, basisOf_eq_foldl de fuel c r hb.2]
  | .ketPlus _, hb, _ => by simp [isBasisWriter] at hb
  | .ketMinus _, hb, _ => by simp [isBasisWriter] at hb

/-- ★ on its own wires, `basisOf w` agrees with EVERY assignment meeting `w`'s cells. -/
theorem basisOf_agrees (de : DefEnv) (fuel : Nat) (c : Ctx) (w : Writer)
    (hw : isBasisWriter w = true) (f0 f : BasisFn)
    (hf : ∀ p ∈ writerCells de fuel c w, f p.1 = p.2) :
    ∀ q ∈ Writer.wires de fuel c w, basisOf de fuel c w f0 q = f q := by
  intro q hq
  rw [basisOf_eq_foldl de fuel c w hw f0, foldl_setAt_cells f _ f0 hf q,
    writerCells_map_fst de fuel c w hw, if_pos hq]

/-! ## §4  A SCALAR-ACTION PROJECTOR CONJUGATES A BASIS PAIR BY A SCALAR -/

/-- `P |a⟩ = χ a |a⟩` for every basis vector gives `P |a⟩⟨b| Pᴴ = χ a · conj (χ b) · |a⟩⟨b|`. -/
theorem conj_outerOf_of_scalarAction (dim : Nat) (P : Square dim) (χ : BasisFn → ℂ)
    (hP : ∀ f, P * f_to_vec dim f = χ f • f_to_vec dim f) (a b : BasisFn) :
    P * outerOf dim a b * Pᴴ = (χ a * star (χ b)) • outerOf dim a b := by
  have hsplit : P * outerOf dim a b * Pᴴ = (P * f_to_vec dim a) * (P * f_to_vec dim b)ᴴ := by
    show P * (f_to_vec dim a * (f_to_vec dim b)ᴴ) * Pᴴ = _
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hsplit, hP a, hP b, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

/-- ★★ **THE ENTRIES OF A STABILISED STATE CARRY THE SCALARS.**  If `P ρ Pᴴ = ρ` and `P` scales
    every basis vector, every entry `ρ i j` equals itself times `χ i · conj (χ j)` — so an entry
    at a pair of labels `P` kills is `0`. -/
theorem entries_of_stab (dim : Nat) (P : Square dim) (χ : BasisFn → ℂ)
    (hP : ∀ f, P * f_to_vec dim f = χ f • f_to_vec dim f) (ρ : DensityMat dim)
    (hρ : P * ρ * Pᴴ = ρ) (i j : Fin (2 ^ dim)) :
    ρ i j = χ (labelOf dim i) * star (χ (labelOf dim j)) * ρ i j := by
  have key : P * ρ * Pᴴ = ∑ a, ∑ b,
      (ρ a b * (χ (labelOf dim a) * star (χ (labelOf dim b)))) •
        outerOf dim (labelOf dim a) (labelOf dim b) := by
    conv_lhs => rw [expand_outerOf dim ρ]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      conj_outerOf_of_scalarAction dim P χ hP, smul_smul]
  have h2 : ρ i j = ρ i j * (χ (labelOf dim i) * star (χ (labelOf dim j))) := by
    have := congrFun (congrFun (hρ.symm.trans key) i) j
    rwa [sum_outerOf_labelOf_apply] at this
  rw [mul_comm]
  exact h2

/-! ## §5  ★★★★★ THE SEMANTIC CORE: A BASIS-WRITER MIDDLE CHAINS THROUGH A PAIR CHANNEL -/

/-- ★★★★★★ **`{wmid} C2 {wpost}` ON ONE STATE, PLUS `wmid`-SUPPORT OF `ρ`, GIVES `wpost` ON
`c_eval C2 ρ`.**  This is the whole content of the sequence rule; the rule itself is plumbing. -/
theorem satisfiesWriter_chain (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (wmid wpost : Writer) (hmidB : isBasisWriter wmid = true) (hpostB : isBasisWriter wpost = true)
    (hcells : ∀ p ∈ writerCells de fuel c wmid, p.1 < dim)
    (hpostIn : ∀ p ∈ writerCells de fuel c wpost, p.1 ∈ Writer.wires de fuel c wmid)
    (C2 : BaseCom dim) (π : BasisFn → BasisFn) (κ : BasisFn → BasisFn → ℂ)
    (hpair : ∀ f g, c_eval C2 (outerOf dim f g) = κ f g • outerOf dim (π f) (π g))
    (hκ : ∀ f, κ f f = 1)
    (hcongr : ∀ f f', (∀ q ∈ Writer.wires de fuel c wmid, f q = f' q) →
      ∀ q ∈ Writer.wires de fuel c wmid, π f q = π f' q)
    (ρmid : DensityMat dim)
    (h1 : satisfiesWriter de fuel c dim wmid ρmid)
    (h2 : satisfiesWriter de fuel c dim wpost
      (c_eval C2 (pureOf dim (basisOf de fuel c wmid (fun _ => false))))) :
    satisfiesWriter de fuel c dim wpost (c_eval C2 ρmid) := by
  -- the two projectors scale basis vectors by their cell indicators
  have hLp_dim : ∀ p ∈ writerCells de fuel c wpost, p.1 < dim := by
    intro p hp
    have hmem : p.1 ∈ (writerCells de fuel c wmid).map Prod.fst := by
      rw [writerCells_map_fst de fuel c wmid hmidB]; exact hpostIn p hp
    obtain ⟨p', hp', hpp'⟩ := List.mem_map.mp hmem
    rw [← hpp']; exact hcells p' hp'
  have hPm : ∀ f, Writer.proj de fuel c dim wmid * f_to_vec dim f
      = cellsInd (writerCells de fuel c wmid) f • f_to_vec dim f := by
    intro f
    rw [writerProj_eq_cellsProj de fuel c dim wmid hmidB]
    exact cellsProj_mul_f_to_vec dim _ hcells f
  have hPp : ∀ f, Writer.proj de fuel c dim wpost * f_to_vec dim f
      = cellsInd (writerCells de fuel c wpost) f • f_to_vec dim f := by
    intro f
    rw [writerProj_eq_cellsProj de fuel c dim wpost hpostB]
    exact cellsProj_mul_f_to_vec dim _ hLp_dim f
  -- h2: the image of the canonical middle state meets every cell of `wpost`
  have hO : c_eval C2 (pureOf dim (basisOf de fuel c wmid (fun _ => false)))
      = outerOf dim (π (basisOf de fuel c wmid (fun _ => false)))
          (π (basisOf de fuel c wmid (fun _ => false))) := by
    show c_eval C2 (outerOf dim _ _) = _
    rw [hpair, hκ, one_smul]
  have hstab2 : ∀ p ∈ writerCells de fuel c wpost,
      π (basisOf de fuel c wmid (fun _ => false)) p.1 = p.2 := by
    simp only [satisfiesWriter] at h2
    rw [hO, conj_outerOf_of_scalarAction dim _ _ hPp] at h2
    by_contra hne
    have hne' : cellsInd (writerCells de fuel c wpost)
        (π (basisOf de fuel c wmid (fun _ => false))) ≠ 1 :=
      fun h => hne ((cellsInd_eq_one_iff _ _).mp h)
    rw [cellsInd_eq_zero_of_ne_one _ _ hne', zero_mul, zero_smul] at h2
    exact outerOf_self_ne_zero dim _ h2.symm
  -- any label meeting `wmid`'s cells is sent by `π` to a label meeting `wpost`'s cells
  have hmeet : ∀ f, cellsInd (writerCells de fuel c wmid) f = 1 →
      cellsInd (writerCells de fuel c wpost) (π f) = 1 := by
    intro f hf
    rw [cellsInd_eq_one_iff] at hf ⊢
    have hπ := hcongr _ f (basisOf_agrees de fuel c wmid hmidB (fun _ => false) f hf)
    intro p hp
    rw [← hπ p.1 (hpostIn p hp)]
    exact hstab2 p hp
  -- expand, push the channel and the projector through the sum, and compare termwise
  simp only [satisfiesWriter] at h1 ⊢
  have hL : c_eval C2 ρmid = ∑ i, ∑ j,
      (ρmid i j * κ (labelOf dim i) (labelOf dim j)) •
        outerOf dim (π (labelOf dim i)) (π (labelOf dim j)) := by
    conv_lhs => rw [expand_outerOf dim ρmid]
    simp only [c_eval_finset_sum, c_eval_smul, hpair, smul_smul]
  rw [hL]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : cellsInd (writerCells de fuel c wmid) (labelOf dim i) = 1
      ∧ cellsInd (writerCells de fuel c wmid) (labelOf dim j) = 1
  · rw [conj_outerOf_of_scalarAction dim _ _ hPp, hmeet _ hij.1, hmeet _ hij.2, star_one,
      one_mul, one_smul]
  · have hz : ρmid i j = 0 := by
      have he := entries_of_stab dim _ _ hPm ρmid h1 i j
      rw [star_cellsInd] at he
      rcases not_and_or.mp hij with hi | hj
      · rw [cellsInd_eq_zero_of_ne_one _ _ hi, zero_mul, zero_mul] at he; exact he
      · rw [cellsInd_eq_zero_of_ne_one _ _ hj, mul_zero, zero_mul] at he; exact he
    rw [hz, zero_mul, zero_smul, zero_smul]


/-! ## §6  ★★★★★★★★ THE RULE -/

/-- ★ **THE SIDE CONDITIONS OF THE RULE, READ IN THE EXTENDED CONTEXT.**  `Writer.wires` depends on
the block's binders (`base`, `n`, …), so the frame facts cannot be stated outside the `∀` prefix —
they sit under it, exactly like the two triples they are combined with.

  1. `wmid`'s cells are in range;
  2. `wpost` names only wires `wmid` names — ⚠ the delete-the-hypothesis control of §7;
  3. `C2` is a PAIR channel `(κ, π)` with `κ f f = 1`, whose action on the named wires depends
     only on the named wires — ⚠ the second control of §7. -/
def ChainFrame (de : DefEnv) (fuel : Nat) (c' : Ctx) (dim : Nat) (C2 : BaseCom dim)
    (wmid wpost : Writer) : Prop :=
  (∀ p ∈ writerCells de fuel c' wmid, p.1 < dim) ∧
  (∀ p ∈ writerCells de fuel c' wpost, p.1 ∈ Writer.wires de fuel c' wmid) ∧
  ∃ (π : BasisFn → BasisFn) (κ : BasisFn → BasisFn → ℂ),
    (∀ f g, c_eval C2 (outerOf dim f g) = κ f g • outerOf dim (π f) (π g)) ∧
    (∀ f, κ f f = 1) ∧
    (∀ f f', (∀ q ∈ Writer.wires de fuel c' wmid, f q = f' q) →
      ∀ q ∈ Writer.wires de fuel c' wmid, π f q = π f' q)

/-- three facts under one binder prefix combine under it — `underBinders_mp2` twice. -/
theorem underBinders_mp3 (de : DefEnv) (fuel : Nat) (bs : List (String × Option SExpr))
    (c : Ctx) (P Q S R : Ctx → Prop) (himp : ∀ c', P c' → Q c' → S c' → R c')
    (hp : underBinders de fuel bs c P) (hq : underBinders de fuel bs c Q)
    (hs : underBinders de fuel bs c S) : underBinders de fuel bs c R :=
  underBinders_mp2 de fuel bs c (fun c' => P c' ∧ Q c') S R
    (fun c' h hs => himp c' h.1 h.2 hs)
    (underBinders_mp2 de fuel bs c P Q (fun c' => P c' ∧ Q c') (fun _ hp hq => ⟨hp, hq⟩) hp hq)
    hs

theorem asWriter_of_ket {m : Assertion} {w : Writer} (h : m.ket = .w w) :
    Assertion.asWriter m = some w := by
  unfold Assertion.asWriter; rw [h]

/-- ★★★★★★★★ **THE SEQUENCE RULE FOR A BASIS-WRITER MIDDLE.**

    {pre} C1 {wmid}      {wmid} C2 {wpost}      ChainFrame
    ─────────────────────────────────────────────────────
                  {pre} C1 ⨾ C2 {wpost}

Mirrors `SpecTriple.seqBlind`'s spelling exactly (same block equations, same `underBinders`
combination), and differs in ONE place: where `seqBlind` needs the middle to be a non-writer and
`C2` to be blind to the forgotten wires, this needs the middle to be a BASIS writer and `C2` to be a
pair channel that reads only the named wires.  Everything else is `satisfiesWriter_chain`. -/
theorem SpecTriple.seqBasisWriter {B1 B2 B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C1 C2 : BaseCom dim} {mid post : Assertion} {wmid wpost : Writer}
    (hbnd1 : B.binders = B1.binders)
    (hbnd2 : B2.binders = B1.binders)
    (hA   : B.assumes = B1.assumes)
    (hE   : B.ensures = B2.ensures)
    (hmid : B1.ensures = B2.assumes)
    (hmidW  : B1.ensures = some mid)  (hmidK  : mid.ket = .w wmid)
    (hmidB  : isBasisWriter wmid = true)
    (hpostW : B2.ensures = some post) (hpostK : post.ket = .w wpost)
    (hpostB : isBasisWriter wpost = true)
    (hside : underBinders de fuel B1.binders c (fun c' => ChainFrame de fuel c' dim C2 wmid wpost))
    (h1 : specTriple B1 de fuel c dim C1)
    (h2 : specTriple B2 de fuel c dim C2) :
    specTriple B de fuel c dim (Com.useq C1 C2) := by
  unfold specTriple at h1 h2 ⊢
  rw [hbnd1]
  rw [hbnd2] at h2
  refine underBinders_mp3 de fuel B1.binders c _ _ _ _ ?_ h1 h2 hside
  intro c h1 h2 hside
  rw [hA, hE]
  cases hb1a : B1.assumes with
  | none => simp only [hb1a] at h1
  | some pre =>
    have hb2a : B2.assumes = some mid := by rw [← hmid]; exact hmidW
    have hwm : Assertion.asWriter mid = some wmid := asWriter_of_ket hmidK
    have hwp : Assertion.asWriter post = some wpost := asWriter_of_ket hpostK
    simp only [hb1a, hmidW, hwm] at h1
    simp only [hb2a, hpostW, hwp] at h2
    simp only [hpostW, hwp]
    -- the middle state `h2` was proved on IS the canonical basis state of `wmid`
    have hmidvec : Assertion.toVec de fuel c dim mid
        = f_to_vec dim (basisOf de fuel c wmid (fun _ => false)) := by
      unfold Assertion.toVec; rw [hmidK]; exact toVec_of_isBasis de fuel c dim wmid hmidB
    rw [hmidvec] at h2
    obtain ⟨hcells, hpostIn, π, κ, hpair, hκ, hcongr⟩ := hside
    -- `c_eval (useq C1 C2) ρ` IS `c_eval C2 (c_eval C1 ρ)` — definitional.
    show satisfiesWriter de fuel c dim wpost (c_eval C2 (c_eval C1 _))
    exact satisfiesWriter_chain de fuel c dim wmid wpost hmidB hpostB hcells hpostIn C2 π κ
      hpair hκ hcongr _ h1 h2

/-! ## §6b  EVERY WELL-TYPED `Gate` TREE IS A PAIR CHANNEL — the `hpair` every arithmetic lane
    supplies.  `κ = 1`, `π = Gate.applyNat g`. -/

open FormalRV.BQAlgo in
/-- ★ a `Gate` tree conjugates basis pairs by `Gate.applyNat` with unit coefficient. -/
theorem gateCom_pair (dim : Nat) (g : Gate) (hwt : Gate.WellTyped dim g) (f h : BasisFn) :
    c_eval (gateCom dim g) (outerOf dim f h)
      = (1 : ℂ) • outerOf dim (Gate.applyNat g f) (Gate.applyNat g h) := by
  rw [c_eval_gateCom_conj g hwt, one_smul]
  exact conj_outerOf_of_basisAction dim _ _ (uc_eval_toUCom_acts_on_basis dim g hwt) f h

/-! ## §7  ★★★ DELETE-THE-HYPOTHESIS CONTROLS

Each control keeps EVERY hypothesis of `satisfiesWriter_chain` but one, and refutes the conclusion.
Both live at `dim = 2` with `wmid = |0⟩_q[0]` and `ρmid = |01⟩⟨01|` (wire 0 low, wire 1 high) —
a state `wmid` supports but whose unnamed wire differs from the canonical middle state. -/

/-- the one-wire zero writer on wire `k`. -/
def wireLow (k : Nat) : Writer := .ketConst false (.one .q (.lit k))

theorem wireLow_cells (de : DefEnv) (fuel : Nat) (c : Ctx) (k : Nat) :
    writerCells de fuel c (wireLow k) = [(k, false)] := by
  simp only [wireLow, writerCells, wires_one_q de fuel c _ k (valN_lit de fuel c k)]
  rfl

theorem wireLow_wires (de : DefEnv) (fuel : Nat) (c : Ctx) (k : Nat) :
    Writer.wires de fuel c (wireLow k) = [k] :=
  wires_one_q de fuel c _ k (valN_lit de fuel c k)

/-- `|01⟩`: wire 1 high, every other wire low. -/
def oneHigh : BasisFn := fun q => q == 1

/-- `wmid = |0⟩_q[0]` supports `|01⟩⟨01|`. -/
theorem ctrl_h1 (de : DefEnv) (fuel : Nat) (c : Ctx) :
    satisfiesWriter de fuel c 2 (wireLow 0) (pureOf 2 oneHigh) := by
  refine satisfiesWriter_of_support de fuel c 2 _ _ (outer_conjTranspose _) ?_
  refine writer_proj_support de fuel c 2 _ rfl oneHigh ?_
  intro p hp
  rw [wireLow_cells] at hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact ⟨by omega, rfl⟩

/-- the canonical middle state of `wmid` is all-low. -/
theorem ctrl_basisOf (de : DefEnv) (fuel : Nat) (c : Ctx) :
    basisOf de fuel c (wireLow 0) (fun _ => false) = fun _ => false := by
  rw [basisOf_eq_foldl de fuel c _ rfl, wireLow_cells]
  funext q
  simp [setAt]

/-- a writer whose cells are all `false` supports the all-low state. -/
theorem ctrl_allLow (de : DefEnv) (fuel : Nat) (c : Ctx) (w : Writer) (hw : isBasisWriter w = true)
    (hc : ∀ p ∈ writerCells de fuel c w, p.1 < 2 ∧ p.2 = false) :
    satisfiesWriter de fuel c 2 w (pureOf 2 (fun _ => false)) := by
  refine satisfiesWriter_of_support de fuel c 2 _ _ (outer_conjTranspose _) ?_
  refine writer_proj_support de fuel c 2 _ hw _ ?_
  intro p hp
  exact ⟨(hc p hp).1, (hc p hp).2.symm⟩

/-- ★ **CONTROL 1 — DELETE `hpostIn`.**  `wpost = |0⟩_q[0] ⊗ |0⟩_q[1]` names wire 1, which `wmid`
does not; `C2 = skip`.  Every other hypothesis holds; the conclusion is FALSE, because `ρmid` has
wire 1 high.  So the rule genuinely needs `wpost` to name only `wmid`'s wires. -/
theorem control_drop_hpostIn (de : DefEnv) (fuel : Nat) (c : Ctx) :
    let wmid := wireLow 0
    let wpost := Writer.tensor (wireLow 0) (wireLow 1)
    let C2 : BaseCom 2 := Com.cskip
    let π : BasisFn → BasisFn := id
    let κ : BasisFn → BasisFn → ℂ := fun _ _ => 1
    let ρmid := pureOf 2 oneHigh
    isBasisWriter wmid = true ∧ isBasisWriter wpost = true ∧
    (∀ p ∈ writerCells de fuel c wmid, p.1 < 2) ∧
    (∀ f g, c_eval C2 (outerOf 2 f g) = κ f g • outerOf 2 (π f) (π g)) ∧
    (∀ f, κ f f = 1) ∧
    (∀ f f', (∀ q ∈ Writer.wires de fuel c wmid, f q = f' q) →
      ∀ q ∈ Writer.wires de fuel c wmid, π f q = π f' q) ∧
    satisfiesWriter de fuel c 2 wmid ρmid ∧
    satisfiesWriter de fuel c 2 wpost (c_eval C2 (pureOf 2 (basisOf de fuel c wmid (fun _ => false)))) ∧
    ¬ satisfiesWriter de fuel c 2 wpost (c_eval C2 ρmid) := by
  intro wmid wpost C2 π κ ρmid
  have hcellsP : writerCells de fuel c wpost = [(0, false), (1, false)] := by
    simp only [wpost, writerCells, wireLow_cells]; rfl
  refine ⟨rfl, rfl, ?_, ?_, fun _ => rfl, ?_, ctrl_h1 de fuel c, ?_, ?_⟩
  · intro p hp; rw [wireLow_cells] at hp; simp only [List.mem_singleton] at hp; subst hp; omega
  · intro f g; show outerOf 2 f g = (1 : ℂ) • outerOf 2 f g; rw [one_smul]
  · intro f f' h q hq; exact h q hq
  · show satisfiesWriter de fuel c 2 wpost (pureOf 2 (basisOf de fuel c wmid (fun _ => false)))
    rw [ctrl_basisOf]
    refine ctrl_allLow de fuel c wpost rfl ?_
    intro p hp
    rw [hcellsP] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by omega, rfl⟩
  · show ¬ satisfiesWriter de fuel c 2 wpost (pureOf 2 oneHigh)
    intro h
    simp only [satisfiesWriter] at h
    have hPp : ∀ f, Writer.proj de fuel c 2 wpost * f_to_vec 2 f
        = cellsInd (writerCells de fuel c wpost) f • f_to_vec 2 f := by
      intro f
      rw [writerProj_eq_cellsProj de fuel c 2 wpost rfl]
      refine cellsProj_mul_f_to_vec 2 _ ?_ f
      intro p hp
      rw [hcellsP] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega
    have hconj := conj_outerOf_of_scalarAction 2 _ _ hPp oneHigh oneHigh
    -- `oneHigh` fails the cell `(1, false)`, so the indicator is `0`
    have hind : cellsInd (writerCells de fuel c wpost) oneHigh = 0 := by
      rw [hcellsP]; simp [cellsInd, oneHigh]
    rw [hind, zero_mul, zero_smul] at hconj
    have : (0 : DensityMat 2) = outerOf 2 oneHigh oneHigh := by
      rw [← hconj]; exact h
    exact outerOf_self_ne_zero 2 oneHigh this.symm

open FormalRV.BQAlgo in
/-- ★ **CONTROL 2 — DELETE THE CONGRUENCE.**  `wpost = wmid = |0⟩_q[0]` (so `hpostIn` is trivial)
and `C2 = CX 1 0` — a pair channel with `κ = 1`, but one whose action on wire 0 READS wire 1, which
`wmid` does not name.  Every other hypothesis holds; the conclusion is FALSE, because `CX 1 0`
flips wire 0 of `|01⟩`.  So the rule genuinely needs `C2`'s action on the named wires to depend
only on the named wires. -/
theorem control_drop_hcongr (de : DefEnv) (fuel : Nat) (c : Ctx) :
    let wmid := wireLow 0
    let wpost := wireLow 0
    let C2 : BaseCom 2 := gateCom 2 (Gate.CX 1 0)
    let π : BasisFn → BasisFn := Gate.applyNat (Gate.CX 1 0)
    let κ : BasisFn → BasisFn → ℂ := fun _ _ => 1
    let ρmid := pureOf 2 oneHigh
    isBasisWriter wmid = true ∧ isBasisWriter wpost = true ∧
    (∀ p ∈ writerCells de fuel c wmid, p.1 < 2) ∧
    (∀ p ∈ writerCells de fuel c wpost, p.1 ∈ Writer.wires de fuel c wmid) ∧
    (∀ f g, c_eval C2 (outerOf 2 f g) = κ f g • outerOf 2 (π f) (π g)) ∧
    (∀ f, κ f f = 1) ∧
    satisfiesWriter de fuel c 2 wmid ρmid ∧
    satisfiesWriter de fuel c 2 wpost (c_eval C2 (pureOf 2 (basisOf de fuel c wmid (fun _ => false)))) ∧
    ¬ satisfiesWriter de fuel c 2 wpost (c_eval C2 ρmid) := by
  intro wmid wpost C2 π κ ρmid
  have hwt : Gate.WellTyped 2 (Gate.CX 1 0) := ⟨by omega, by omega, by omega⟩
  refine ⟨rfl, rfl, ?_, ?_, fun f g => gateCom_pair 2 _ hwt f g, fun _ => rfl,
    ctrl_h1 de fuel c, ?_, ?_⟩
  · intro p hp; rw [wireLow_cells] at hp; simp only [List.mem_singleton] at hp; subst hp; omega
  · intro p hp; rw [wireLow_cells] at hp; rw [wireLow_wires]
    simp only [List.mem_singleton] at hp; subst hp; exact List.mem_singleton.mpr rfl
  · show satisfiesWriter de fuel c 2 wpost
      (c_eval (gateCom 2 (Gate.CX 1 0)) (pureOf 2 (basisOf de fuel c wmid (fun _ => false))))
    rw [ctrl_basisOf, c_eval_gateCom _ hwt]
    have hact : Gate.applyNat (Gate.CX 1 0) (fun _ => false) = fun _ => false := by
      funext q; simp [Gate.applyNat, update]
    rw [hact]
    refine ctrl_allLow de fuel c wpost rfl ?_
    intro p hp; rw [wireLow_cells] at hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by omega, rfl⟩
  · show ¬ satisfiesWriter de fuel c 2 wpost (c_eval (gateCom 2 (Gate.CX 1 0)) (pureOf 2 oneHigh))
    rw [c_eval_gateCom _ hwt]
    intro h
    simp only [satisfiesWriter] at h
    have hPp : ∀ f, Writer.proj de fuel c 2 wpost * f_to_vec 2 f
        = cellsInd (writerCells de fuel c wpost) f • f_to_vec 2 f := by
      intro f
      rw [writerProj_eq_cellsProj de fuel c 2 wpost rfl]
      refine cellsProj_mul_f_to_vec 2 _ ?_ f
      intro p hp; rw [wireLow_cells] at hp; simp only [List.mem_singleton] at hp; subst hp; omega
    have hconj := conj_outerOf_of_scalarAction 2 _ _ hPp
      (Gate.applyNat (Gate.CX 1 0) oneHigh) (Gate.applyNat (Gate.CX 1 0) oneHigh)
    -- `CX 1 0` raises wire 0 of `|01⟩`, so `wpost`'s cell `(0, false)` fails
    have hind : cellsInd (writerCells de fuel c wpost) (Gate.applyNat (Gate.CX 1 0) oneHigh) = 0 := by
      rw [wireLow_cells]; simp [cellsInd, oneHigh, Gate.applyNat, update]
    rw [hind, zero_mul, zero_smul] at hconj
    have : (0 : DensityMat 2) = outerOf 2 (Gate.applyNat (Gate.CX 1 0) oneHigh)
        (Gate.applyNat (Gate.CX 1 0) oneHigh) := by
      rw [← hconj]; exact h
    exact outerOf_self_ne_zero 2 _ this.symm

/-! ## §8  THE GATES -/

#verify_clean FormalRV.QParamSpec.SeqBasisWriter.expand_outerOf
#verify_clean FormalRV.QParamSpec.SeqBasisWriter.cellsProj_mul_f_to_vec
#verify_clean FormalRV.QParamSpec.SeqBasisWriter.writerProj_eq_cellsProj
#verify_clean FormalRV.QParamSpec.SeqBasisWriter.basisOf_agrees
#verify_clean FormalRV.QParamSpec.SeqBasisWriter.conj_outerOf_of_scalarAction
#verify_clean FormalRV.QParamSpec.SeqBasisWriter.entries_of_stab
#verify_clean FormalRV.QParamSpec.SeqBasisWriter.satisfiesWriter_chain
#verify_clean FormalRV.QParamSpec.SeqBasisWriter.SpecTriple.seqBasisWriter
#verify_clean FormalRV.QParamSpec.SeqBasisWriter.gateCom_pair
#verify_clean FormalRV.QParamSpec.SeqBasisWriter.control_drop_hpostIn
#verify_clean FormalRV.QParamSpec.SeqBasisWriter.control_drop_hcongr

end FormalRV.QParamSpec.SeqBasisWriter
