import FormalRV.QParamPPM.CczTeleport.And.AndKraus
import FormalRV.QParamPPM.CczTeleport.And.AndSteps

/-!
# The AND cell as commands, and its branch sum

`andCom` is the Toffoli template of a machine without mixed products (OCaml `Ppmc.and_tel`,
docs/design/CCZ_SELECTION_PASS.md §8.17) as commands, statement by statement: the resets and the
preparations of `|CCZ>` on `W 3, W 4, W 5` and of `|Y+>` on `W 6`, `W 7`, `W 8`; the twelve
recorded measurements `andMeasL` into the records `R 0 … R 11`; the two fix-up blocks `B5`, `B6`
under the records 5 and 6; and the 27 guarded frames `andFramesL`.  The fix-ups are abstract
blocks with a capsule (a `CNOT` into the target, then junk), as the `CZ` blocks of `cczCom`.

`and_tail_branch`: on one branch of the measurements, the blocks and the frames give the branch
operator `andK`.  `and_body`: after the resets, the cell is the sum over the 2¹² outcomes of
`andK` with the records written and the fired blocks' junk.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.PauliMeasurementChannel FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.Compile.Passes.Fusion
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

section template

variable (W : Fin 9 → Fin dim) (rr : Fin 6 → Nat) (M : Nat) (R : Fin 12 → Nat)
  (Fa Fb Ft Fx B5 B6 : BaseCom dim)

/-- The twelve recorded measurements, in the template's order. -/
def andMeasL : List MeasItem :=
  [ ([⟨W 6, .z⟩, ⟨W 7, .z⟩, ⟨W 8, .z⟩], R 0), ([⟨W 8, .x⟩], R 1)
  , ([⟨W 5, .z⟩, ⟨W 6, .z⟩], R 2), ([⟨W 5, .x⟩], R 3), ([⟨W 6, .x⟩], R 4)
  , ([⟨W 0, .z⟩, ⟨W 3, .z⟩], R 5), ([⟨W 1, .z⟩, ⟨W 4, .z⟩], R 6)
  , ([⟨W 3, .x⟩], R 7), ([⟨W 4, .x⟩], R 8)
  , ([⟨W 2, .x⟩], R 9), ([⟨W 2, .z⟩, ⟨W 7, .z⟩], R 10), ([⟨W 7, .x⟩], R 11) ]

/-- The guards of the `X` frames on the target: none, the records 0, 1, 3, 4, 10, and 5 ∧ 6. -/
def andXG : List (List Nat) := [[], [R 0], [R 1], [R 3], [R 4], [R 10], [R 5, R 6]]

/-- The guards of `k = 1 + [0] + [1] + [2] + [9] + [11]`, under the guards `u`. -/
def andKG (u : List Nat) : List (List Nat) :=
  [u, u ++ [R 0], u ++ [R 1], u ++ [R 2], u ++ [R 9], u ++ [R 11]]

/-- The 27 guarded frames, in the template's order: `X_t`, then `Z_t^k`, `Z_a^([7] + [6]k)`,
`Z_b^([8] + [5]k)`. -/
noncomputable def andFramesL : List (FrameItem dim) :=
  (andXG R).map (fun g ↦ (g, Fx, pad_u dim (W 2) σx)) ++
    ((andKG R []).map (fun g ↦ (g, Ft, pad_u dim (W 2) σz)) ++
      (([R 7] :: andKG R [R 6]).map (fun g ↦ (g, Fa, pad_u dim (W 0) σz)) ++
        ([R 8] :: andKG R [R 5]).map (fun g ↦ (g, Fb, pad_u dim (W 1) σz))))

/-- The cell after its preparations: the measurements, the two guarded blocks, the frames. -/
noncomputable def andTailCom : BaseCom dim :=
  Com.useq (measAll M (andMeasL W R))
    (Com.useq (Com.meas (R 5) B5 Com.cskip) (Com.useq (Com.meas (R 6) B6 Com.cskip)
      (framesCom (andFramesL W R Fa Fb Ft Fx))))

/-- **The AND cell**: reset and prepare `|CCZ>` on `W 3, W 4, W 5`; reset and prepare `|Y+>` on
`W 6`, `W 7`, `W 8`; then `andTailCom`. -/
noncomputable def andCom : BaseCom dim :=
  Com.useq (resetCom (W 3) (W 4) (W 5) (rr 0) (rr 1) (rr 2))
    (Com.useq (prepCom (W 3) (W 4) (W 5))
      (Com.useq (Com.useq (mzIntoComC dim (W 6) (rr 3)) (prepYComC dim (W 6)))
        (Com.useq (Com.useq (mzIntoComC dim (W 7) (rr 4)) (prepYComC dim (W 7)))
          (Com.useq (Com.useq (mzIntoComC dim (W 8) (rr 5)) (prepYComC dim (W 8)))
            (andTailCom W M R Fa Fb Ft Fx B5 B6)))))

/-- The six resets of the cell: site and record. -/
def andResetL : List (Nat × Nat) :=
  [(W 3, rr 0), (W 4, rr 1), (W 5, rr 2), (W 6, rr 3), (W 7, rr 4), (W 8, rr 5)]

/-- The data and site wires. -/
def andD : List Nat := [(W 0 : Nat), W 1, W 2, W 3, W 4, W 5, W 6, W 7, W 8]

theorem mem_andD (k : Fin 9) : (W k : Nat) ∈ andD W := by
  fin_cases k <;> simp [andD]

theorem not_mem_andD {w : Nat} (h : ∀ k : Fin 9, w ≠ (W k : Nat)) : w ∉ andD W := by
  simp only [andD, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8⟩

/-- The outcomes of a branch, by record number. -/
def andBits (o : Outs (andMeasL W R)) : Fin 12 → Bool :=
  ![o.1, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2.1, o.2.2.2.2.2.1, o.2.2.2.2.2.2.1,
    o.2.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.2.2.2.1,
    o.2.2.2.2.2.2.2.2.2.2.2.1]

/-- The branch operator of an outcome. -/
noncomputable def andKo (o : Outs (andMeasL W R)) : Square dim :=
  andK W (andBits W R o 0) (andBits W R o 1) (andBits W R o 2) (andBits W R o 3)
    (andBits W R o 4) (andBits W R o 5) (andBits W R o 6) (andBits W R o 7) (andBits W R o 8)
    (andBits W R o 9) (andBits W R o 10) (andBits W R o 11)

theorem recsOf_andMeasL : recsOf (andMeasL W R) =
    [R 0, R 1, R 2, R 3, R 4, R 5, R 6, R 7, R 8, R 9, R 10, R 11] := rfl

theorem mem_recsOf_andMeasL (j : Fin 12) : R j ∈ recsOf (andMeasL W R) := by
  rw [recsOf_andMeasL]
  fin_cases j <;> simp

theorem valOf_andMeasL (hR : Function.Injective R) (o : Outs (andMeasL W R)) (j : Fin 12) :
    valOf (andMeasL W R) o (R j) = andBits W R o j := by
  fin_cases j <;> simp [valOf, andMeasL, andBits, hR.eq_iff]

theorem projsK_andMeasL (o : Outs (andMeasL W R)) :
    projsK (andMeasL W R) o (andPrepP W) =
      andMeasK W (andBits W R o 0) (andBits W R o 1) (andBits W R o 2) (andBits W R o 3)
        (andBits W R o 4) (andBits W R o 5) (andBits W R o 6) (andBits W R o 7) (andBits W R o 8)
        (andBits W R o 9) (andBits W R o 10) (andBits W R o 11) := rfl

/-! ## The frames of a branch -/

theorem andXG_parity (val : Nat → Bool) :
    parityOf val (andXG R) =
      andEx (andC1 (val (R 0)) (val (R 1)) (val (R 3)) (val (R 4))) (val (R 5)) (val (R 6))
        (val (R 10)) := by
  simp only [andXG, parityOf, List.all_cons, List.all_nil, Bool.and_true]
  generalize val (R 0) = v0
  generalize val (R 1) = v1
  generalize val (R 3) = v3
  generalize val (R 4) = v4
  generalize val (R 5) = v5
  generalize val (R 6) = v6
  generalize val (R 10) = v10
  revert v0 v1 v3 v4 v5 v6 v10
  decide

theorem andKG_parity (val : Nat → Bool) (u : List Nat) :
    parityOf val (andKG R u) =
      (u.all val && andKz (andK1 (val (R 0)) (val (R 1)) (val (R 2))) (val (R 9))
      (val (R 11))) := by
  simp only [andKG, parityOf, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  generalize u.all val = a
  generalize val (R 0) = v0
  generalize val (R 1) = v1
  generalize val (R 2) = v2
  generalize val (R 9) = v9
  generalize val (R 11) = v11
  revert a v0 v1 v2 v9 v11
  decide

theorem pad_σz_sq (q : Fin dim) : pad_u dim q σz * pad_u dim q σz = 1 := by
  rw [pad_u_mul_pad_u, σz_mul_σz, σi_eq_one, pad_u_one q.isLt]

theorem pad_σx_sq (q : Fin dim) : pad_u dim q σx * pad_u dim q σx = 1 := by
  rw [pad_u_mul_pad_u, σx_mul_σx, σi_eq_one, pad_u_one q.isLt]

/-- **The 27 guarded frames of a branch** are the four frames `X_t^andEx`, `Z_t^andKz`,
`Z_a^andEa`, `Z_b^andEb` at the branch's outcomes. -/
theorem and_framesK (hR : Function.Injective R) (o : Outs (andMeasL W R)) :
    framesK (valOf (andMeasL W R) o) (andFramesL W R Fa Fb Ft Fx) =
      ifD (andEb (andK1 (andBits W R o 0) (andBits W R o 1) (andBits W R o 2)) (andBits W R o 5)
          (andBits W R o 8) (andBits W R o 9) (andBits W R o 11)) (pad_u dim (W 1) σz) *
        (ifD (andEa (andK1 (andBits W R o 0) (andBits W R o 1) (andBits W R o 2))
            (andBits W R o 6) (andBits W R o 7) (andBits W R o 9) (andBits W R o 11))
            (pad_u dim (W 0) σz) *
          (ifD (andKz (andK1 (andBits W R o 0) (andBits W R o 1) (andBits W R o 2))
              (andBits W R o 9) (andBits W R o 11)) (pad_u dim (W 2) σz) *
            ifD (andEx (andC1 (andBits W R o 0) (andBits W R o 1) (andBits W R o 3)
              (andBits W R o 4)) (andBits W R o 5) (andBits W R o 6) (andBits W R o 10))
              (pad_u dim (W 2) σx))) := by
  unfold andFramesL
  rw [framesK_append, framesK_append, framesK_append, framesK_group _ _ (pad_σx_sq (W 2)),
    framesK_group _ _ (pad_σz_sq (W 2)), framesK_group _ _ (pad_σz_sq (W 0)),
    framesK_group _ _ (pad_σz_sq (W 1))]
  simp only [parityOf, andXG_parity, andKG_parity, List.all_cons, List.all_nil, Bool.and_true,
    Bool.true_and, valOf_andMeasL W R hR, Matrix.mul_assoc]
  rw [Bool.xor_comm (andBits W R o 5 && _), Bool.xor_comm (andBits W R o 6 && _)]
  rfl

/-! ## Hypotheses -/

/-- The cell's wires are distinct: data and sites `W`, reset records `rr`, the parity wire `M`,
measurement records `R`. -/
structure AndWires (dim : Nat) (W : Fin 9 → Fin dim) (rr : Fin 6 → Nat) (M : Nat)
    (R : Fin 12 → Nat) : Prop where
  hW : Function.Injective W
  hrr : Function.Injective rr
  hR : Function.Injective R
  rr_lt : ∀ i, rr i < dim
  R_lt : ∀ j, R j < dim
  M_lt : M < dim
  rr_W : ∀ i k, rr i ≠ (W k : Nat)
  R_W : ∀ j k, R j ≠ (W k : Nat)
  M_W : ∀ k, M ≠ (W k : Nat)
  rr_R : ∀ i j, rr i ≠ R j
  rr_M : ∀ i, rr i ≠ M
  R_M : ∀ j, R j ≠ M

/-- The two fix-up blocks: on a state clean on the parity wire and its own wires `WB`, each is
`CNOT` from a control into the target, then junk `J` on the wires `WJ`. -/
structure AndBlocks (W : Fin 9 → Fin dim) (rr : Fin 6 → Nat) (M : Nat) (R : Fin 12 → Nat)
    (B5 B6 : BaseCom dim) (J5 J6 : DensityMat dim → DensityMat dim)
    (WB5 WB6 WJ5 WJ6 : List Nat) : Prop where
  hB5 : ∀ σ, CleanOn dim (M :: WB5) σ → c_eval B5 σ = J5 (conjBy (cnotP (W 1) (W 2)) σ)
  hB6 : ∀ σ, CleanOn dim (M :: WB6) σ → c_eval B6 σ = J6 (conjBy (cnotP (W 0) (W 2)) σ)
  hJ5 : LocalJ WJ5 J5
  hJ6 : LocalJ WJ6 J6
  WB_lt : ∀ w ∈ WB5 ++ WB6, w < dim
  WB_W : ∀ w ∈ WB5 ++ WB6, ∀ k, w ≠ (W k : Nat)
  WB_rr : ∀ w ∈ WB5 ++ WB6, ∀ i, w ≠ rr i
  WB_R : ∀ w ∈ WB5 ++ WB6, ∀ j, w ≠ R j
  WJ_W : ∀ w ∈ WJ5 ++ WJ6, ∀ k, w ≠ (W k : Nat)
  WJ_R : ∀ w ∈ WJ5 ++ WJ6, ∀ j, w ≠ R j
  WJ_M : ∀ w ∈ WJ5 ++ WJ6, w ≠ M
  WB6_J5 : ∀ w ∈ WB6, w ∉ WJ5

/-- The four frames are the Paulis `Z_a`, `Z_b`, `Z_t`, `X_t`. -/
structure AndFrames (W : Fin 9 → Fin dim) (Fa Fb Ft Fx : BaseCom dim) : Prop where
  hFa : ∀ σ, c_eval Fa σ = conjBy (pad_u dim (W 0) σz) σ
  hFb : ∀ σ, c_eval Fb σ = conjBy (pad_u dim (W 1) σz) σ
  hFt : ∀ σ, c_eval Ft σ = conjBy (pad_u dim (W 2) σz) σ
  hFx : ∀ σ, c_eval Fx σ = conjBy (pad_u dim (W 2) σx) σ

/-- The junk of the fired blocks of a branch. -/
noncomputable def andGo (J5 J6 : DensityMat dim → DensityMat dim) (b5 b6 : Bool) :
    DensityMat dim → DensityMat dim :=
  if b6 then J6 ∘ (if b5 then J5 ∘ id else id) else (if b5 then J5 ∘ id else id)

theorem localJ_andGo {J5 J6 : DensityMat dim → DensityMat dim} {WJ5 WJ6 : List Nat}
    (h5 : LocalJ WJ5 J5) (h6 : LocalJ WJ6 J6) (b5 b6 : Bool) :
    LocalJ (WJ5 ++ WJ6) (andGo J5 J6 b5 b6) := by
  have g1 : LocalJ WJ5 (if b5 then J5 ∘ id else id) := by
    cases b5
    · exact (LocalJ.id []).mono (fun _ h ↦ by simp at h)
    · exact (LocalJ.id []).comp h5
  unfold andGo
  cases b6
  · exact g1.mono (fun w hw ↦ List.mem_append_left _ hw)
  · exact g1.comp h6

theorem within_cnotP {S : List Nat} {u t : Nat} (hu : u ∈ S) (ht : t ∈ S) :
    Within (dim := dim) S (cnotP u t) :=
  ((Within.pad ht _).mul ((Within.eigP' (Within.pad hu _)).add
    ((Within.eigM' (Within.pad hu _)).mul (Within.pad ht _)))).mul (Within.pad ht _)

theorem within_andPrepP (hW : Function.Injective W) : Within (andD W) (andPrepP W) := by
  have hne : ∀ i j : Fin 9, i ≠ j → W i ≠ W j := fun i j h e ↦ h (hW e)
  exact (Within.pad (mem_andD W 8) _).mul ((Within.pad (mem_andD W 7) _).mul
    ((Within.pad (mem_andD W 6) _).mul (within_prepP (mem_andD W 3) (mem_andD W 4) (mem_andD W 5)
      (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 4 5 (by decide)))))

theorem andMeasL_qubits : ∀ x ∈ andMeasL W R, ∀ f ∈ x.1, f.qubit ∈ andD W := by
  simp [andMeasL, mem_andD]

theorem exists_of_mem_recs {r : Nat} (h : r ∈ recsOf (andMeasL W R)) : ∃ j, r = R j := by
  rw [recsOf_andMeasL] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> exact ⟨_, h⟩

theorem andFramesL_ok (hf : AndFrames W Fa Fb Ft Fx) (hRW : ∀ j k, R j ≠ (W k : Nat)) :
    ∀ x ∈ andFramesL W R Fa Fb Ft Fx, (∀ σ, c_eval x.2.1 σ = conjBy x.2.2 σ) ∧
      (∀ r ∈ recsOf (andMeasL W R), CommutesAt x.2.2 r) ∧ (∀ r ∈ x.1, r ∈ recsOf (andMeasL W R)) ∧
      Within (andD W) x.2.2 := by
  have cm : ∀ (k : Fin 9) (V : Matrix (Fin 2) (Fin 2) ℂ), ∀ r ∈ recsOf (andMeasL W R),
      CommutesAt (pad_u dim (W k) V) r := by
    intro k V r hr
    obtain ⟨j, rfl⟩ := exists_of_mem_recs W R hr
    exact pad_commutesAt (Ne.symm (hRW j k)) V
  have gX : ∀ g ∈ andXG R, ∀ r ∈ g, r ∈ recsOf (andMeasL W R) := by
    simp [andXG, recsOf_andMeasL]
  have gK : ∀ u : List Nat, (∀ r ∈ u, r ∈ recsOf (andMeasL W R)) →
      ∀ g ∈ andKG R u, ∀ r ∈ g, r ∈ recsOf (andMeasL W R) := by
    intro u hu g hg r hr
    have hmem : ∀ j, R j ∈ recsOf (andMeasL W R) := mem_recsOf_andMeasL W R
    simp only [andKG, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hu r hr
    all_goals
      rcases List.mem_append.mp hr with h | h
      · exact hu r h
      · rw [List.mem_singleton] at h; subst h; exact hmem _
  intro x hx
  simp only [andFramesL, List.mem_append, List.mem_map, List.mem_cons] at hx
  rcases hx with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · exact ⟨hf.hFx, cm 2 _, gX g hg, Within.pad (mem_andD W 2) _⟩
  · exact ⟨hf.hFt, cm 2 _, gK [] (by simp) g hg, Within.pad (mem_andD W 2) _⟩
  · refine ⟨hf.hFa, cm 0 _, ?_, Within.pad (mem_andD W 0) _⟩
    rcases hg with rfl | hg
    · simp [recsOf_andMeasL]
    · exact gK [R 6] (by simp [recsOf_andMeasL]) g hg
  · refine ⟨hf.hFb, cm 1 _, ?_, Within.pad (mem_andD W 1) _⟩
    rcases hg with rfl | hg
    · simp [recsOf_andMeasL]
    · exact gK [R 5] (by simp [recsOf_andMeasL]) g hg

/-! ## One branch through the blocks and the frames -/

/-- **The two guarded blocks and the 27 guarded frames on one branch**: the branch's projectors
on the preparation become the branch operator `andK`, under the junk of the fired blocks. -/
theorem and_tail_branch {J5 J6 : DensityMat dim → DensityMat dim} {WB5 WB6 WJ5 WJ6 : List Nat}
    (hw : AndWires dim W rr M R) (hb : AndBlocks W rr M R B5 B6 J5 J6 WB5 WB6 WJ5 WJ6)
    (hf : AndFrames W Fa Fb Ft Fx) (o : Outs (andMeasL W R)) (T : DensityMat dim)
    (hT : ∀ j, SuppAt dim (R j) (andBits W R o j) T)
    (hTc : CleanOn dim (M :: (WB5 ++ WB6)) T) :
    c_eval (Com.useq (Com.meas (R 5) B5 Com.cskip) (Com.useq (Com.meas (R 6) B6 Com.cskip)
        (framesCom (andFramesL W R Fa Fb Ft Fx))))
        (conjBy (projsK (andMeasL W R) o (andPrepP W)) T) =
      andGo J5 J6 (andBits W R o 5) (andBits W R o 6) (conjBy (andKo W R o) T) := by
  set K0 := projsK (andMeasL W R) o (andPrepP W) with hK0
  have WK0 : Within (andD W) K0 :=
    within_projsK _ (andMeasL_qubits W R) o (within_andPrepP W hw.hW)
  have RD : ∀ j, R j ∉ andD W := fun j ↦ not_mem_andD W (hw.R_W j)
  have MD : M ∉ andD W := not_mem_andD W hw.M_W
  have BD : ∀ w ∈ WB5 ++ WB6, w ∉ andD W := fun w h ↦ not_mem_andD W (hb.WB_W w h)
  have JD : ∀ w ∈ WJ5 ++ WJ6, w ∉ andD W := fun w h ↦ not_mem_andD W (hb.WJ_W w h)
  have RJ : ∀ j, R j ∉ WJ5 ++ WJ6 := fun j h ↦ hb.WJ_R _ h j rfl
  have MJ : M ∉ WJ5 ++ WJ6 := fun h ↦ hb.WJ_M _ h rfl
  have WC5 : Within (andD W) (cnotP (dim := dim) (W 1) (W 2)) :=
    within_cnotP (mem_andD W 1) (mem_andD W 2)
  have WC6 : Within (andD W) (cnotP (dim := dim) (W 0) (W 2)) :=
    within_cnotP (mem_andD W 0) (mem_andD W 2)
  -- the block under record 5
  have s1 : c_eval (Com.meas (R 5) B5 Com.cskip) (conjBy K0 T) =
      (if andBits W R o 5 then J5 ∘ id else id)
        (conjBy (ifD (andBits W R o 5) (cnotP (W 1) (W 2)) * K0) T) :=
    block_one (R 5) B5 (cnotP (W 1) (W 2)) J5 (M :: WB5) hb.hB5 [] (by simp) id (LocalJ.id [])
      (by simp) (by simp) K0 (WK0 _ (RD 5))
      (fun w h ↦ by
        rcases List.mem_cons.mp h with rfl | h
        · exact WK0 _ MD
        · exact WK0 _ (BD w (List.mem_append_left _ h)))
      T _ (hT 5) (cleanOn_mono (fun w h ↦ by
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)) hTc)
  have g1 : LocalJ WJ5 (if andBits W R o 5 then J5 ∘ id else id) := by
    cases andBits W R o 5
    · exact (LocalJ.id []).mono (fun _ h ↦ by simp at h)
    · exact (LocalJ.id []).comp hb.hJ5
  have WK1 : Within (andD W) (ifD (andBits W R o 5) (cnotP (W 1) (W 2)) * K0) :=
    (Within.ite WC5).mul WK0
  -- the block under record 6
  have s2 := block_one (R 6) B6 (cnotP (W 0) (W 2)) J6 (M :: WB6) hb.hB6 WJ5
    (fun w h ↦ WC6 w (JD w (List.mem_append_left _ h)))
    (if andBits W R o 5 then J5 ∘ id else id) g1 (fun h ↦ RJ 6 (List.mem_append_left _ h))
    (fun w h ↦ by
      rcases List.mem_cons.mp h with rfl | h
      · exact fun h' ↦ MJ (List.mem_append_left _ h')
      · exact hb.WB6_J5 w h)
    (ifD (andBits W R o 5) (cnotP (W 1) (W 2)) * K0) (WK1 _ (RD 6))
    (fun w h ↦ by
      rcases List.mem_cons.mp h with rfl | h
      · exact WK1 _ MD
      · exact WK1 _ (BD w (List.mem_append_right _ h)))
    T _ (hT 6) (cleanOn_mono (fun w h ↦ by
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ h)) hTc)
  have g2 : LocalJ (WJ5 ++ WJ6) (andGo J5 J6 (andBits W R o 5) (andBits W R o 6)) :=
    localJ_andGo hb.hJ5 hb.hJ6 _ _
  have WK2 : Within (andD W) (ifD (andBits W R o 6) (cnotP (W 0) (W 2)) *
      (ifD (andBits W R o 5) (cnotP (W 1) (W 2)) * K0)) := (Within.ite WC6).mul WK1
  -- the frames
  have hFL := andFramesL_ok W R Fa Fb Ft Fx hf hw.R_W
  have WF : Within (andD W) (framesK (valOf (andMeasL W R) o) (andFramesL W R Fa Fb Ft Fx)) :=
    within_framesK _ _ (fun x hx ↦ (hFL x hx).2.2.2)
  simp only [c_eval_useq]
  rw [s1, s2]
  show c_eval (framesCom (andFramesL W R Fa Fb Ft Fx))
      (andGo J5 J6 (andBits W R o 5) (andBits W R o 6) _) = _
  rw [framesCom_eval (valOf (andMeasL W R) o) (recsOf (andMeasL W R)) _
      (fun x hx ↦ ⟨(hFL x hx).1, (hFL x hx).2.1, (hFL x hx).2.2.1⟩) _
      (fun r hr ↦ by
        obtain ⟨j, rfl⟩ := exists_of_mem_recs W R hr
        rw [valOf_andMeasL W R hw.hR]
        exact g2.supp (RJ j) _ (suppAt_conjBy _ ((WK2 _ (RD j)).proj _) (hT j))),
    g2.conj (fun w h ↦ WF w (JD w h)), ← conjBy_mul, and_framesK W R Fa Fb Ft Fx hw.hR o]
  unfold andKo andK
  rw [← projsK_andMeasL W R o]
  simp only [Matrix.mul_assoc]
  rfl

/-! ## The branch sum -/

theorem andMeasL_ok (hw : AndWires dim W rr M R) :
    ∀ x ∈ andMeasL W R, (x.1.map PFactor.qubit).Nodup ∧
      (∀ f ∈ x.1, f.qubit < dim ∧ f.qubit ∈ andD W) ∧ x.2 ∉ andD W ∧ x.2 ≠ M := by
  intro x hx
  simp only [andMeasL, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [Fin.val_inj, hw.hW.eq_iff], by simp [mem_andD],
      not_mem_andD W (hw.R_W _), hw.R_M _⟩

theorem andRecs_nodup (hR : Function.Injective R) : (recsOf (andMeasL W R)).Nodup := by
  rw [recsOf_andMeasL]
  simp [hR.eq_iff]

/-- **The cell after its preparations is the sum over its 2¹² branches**: on the preparation of
a state clean on the parity wire, the records and the blocks' wires, each branch is `andK` with
its records written, under the junk of its fired blocks. -/
theorem and_tail {J5 J6 : DensityMat dim → DensityMat dim} {WB5 WB6 WJ5 WJ6 : List Nat}
    (hw : AndWires dim W rr M R) (hb : AndBlocks W rr M R B5 B6 J5 J6 WB5 WB6 WJ5 WJ6)
    (hf : AndFrames W Fa Fb Ft Fx) (τ : DensityMat dim) (hτM : SuppAt dim M false τ)
    (hτR : ∀ j, SuppAt dim (R j) false τ) (hτB : CleanOn dim (WB5 ++ WB6) τ) :
    c_eval (andTailCom W M R Fa Fb Ft Fx B5 B6) (conjBy (andPrepP W) τ) =
      ∑ o : Outs (andMeasL W R), andGo J5 J6 (andBits W R o 5) (andBits W R o 6)
        (conjBy (andKo W R o) (writes (andMeasL W R) o τ)) := by
  have hm := measAll_step M (andD W) hw.M_lt (not_mem_andD W hw.M_W) (andMeasL W R)
    (andMeasL_ok W rr M R hw) (ι := Unit) (fun _ ↦ andPrepP W) (fun _ ↦ τ)
    (fun _ ↦ within_andPrepP W hw.hW) (fun _ ↦ hτM)
  rw [Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_unique] at hm
  unfold andTailCom
  rw [c_eval_useq, hm, BaseCom.c_eval_finset_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  have hrec : ∀ r ∈ recsOf (andMeasL W R), r < dim ∧ SuppAt dim r false τ := by
    intro r hr
    obtain ⟨j, rfl⟩ := exists_of_mem_recs W R hr
    exact ⟨hw.R_lt j, hτR j⟩
  refine and_tail_branch W rr M R Fa Fb Ft Fx B5 B6 hw hb hf o _ (fun j ↦ ?_) (fun w hw' ↦ ?_)
  · have h := writes_val (andMeasL W R) (andRecs_nodup W R hw.hR) o hrec (R j)
      (mem_recsOf_andMeasL W R j)
    rwa [valOf_andMeasL W R hw.hR] at h
  · refine writes_other _ o (fun hr ↦ ?_) ?_
    · obtain ⟨j, e⟩ := exists_of_mem_recs W R hr
      rcases List.mem_cons.mp hw' with rfl | h
      · exact hw.R_M j e.symm
      · exact hb.WB_R w h j e
    · rcases List.mem_cons.mp hw' with rfl | h
      · exact hτM
      · exact hτB w h

end template

end FormalRV.QParamPPM.CczTeleport
