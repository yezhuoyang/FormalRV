import FormalRV.Audit.Semantic.Shared.Lookup.UnaryQROM
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.ParityGridPair

/-!
# The phase leaf: a lookup that phases by a record parity

An unlookup's phase lookup (Jacinto2026's `jcUnlookup`) has a leaf that writes nothing: for each
cell `j` of a one-hot register `[uB, uB + nU)` it applies `CZ(c, u_j)` once for every record
`cb + i` that reads `1` among those entry `b`'s mask selects (`when ⊕ i < W . (c[cb + i] ∧ msk):
CZ(c, u_j)`).  On a pair of labels whose records agree (`RecAgree`), the leaf is the phase
`(-1)^count` on each label (`phaseLeaf_pair`), the count reading only the records and the
register.  `phaseSplit_pair` is the split lookup with it: each label takes the phase of the entry
at its full address, and nothing else moves.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Shared.UnaryQROM

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParamSpec.Hoare (XCov_czCom XCov_comAsc)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.QParamSpec.BasisAsc (ascCom ascCom_succ ascCom_zero ascCom_eq_foldl)
open FormalRV.QParamSpec.BasisCZ (czCom)
open FormalRV.Examples.Lookup.SegCohGeneric (mix XCov XCov_meas XCov_skip XCov_useq)
open FormalRV.Shor.ProgramAdapters.ParityGridPair (parCell parCell_pair ascCom_sign ind)

theorem comAsc_eq_ascCom {dim : Nat} (cell : Nat → BaseCom dim) :
    ∀ n, comAsc cell n = ascCom dim cell n
  | 0 => rfl
  | n + 1 => by
      show Com.useq (comAsc cell n) (cell n) = Com.useq (ascCom dim cell n) (cell n)
      rw [comAsc_eq_ascCom cell n]

section PhaseLeaf

variable {dim : Nat} (msk : Nat → Nat → Nat → Bool) (W cb uB nU : Nat)

/-- the phase leaf at control `c` for entry `b`: `msk b j i` selects record `i` for cell `j` -/
noncomputable def phaseLeaf (c b : Nat) : BaseCom dim :=
  comAsc (fun j ↦ ascCom dim (fun i ↦ parCell dim (msk b j i) (cb + i) c (uB + j)) W) nU

/-- the wires the leaf reads: the records and the one-hot register -/
def phaseTgt (w : Nat) : Prop := (cb ≤ w ∧ w < cb + W) ∨ (uB ≤ w ∧ w < uB + nU)

/-- the label pairs the leaf acts cleanly on: their records agree -/
def RecAgree (F G : Nat → Bool) : Prop := ∀ i, i < W → F (cb + i) = G (cb + i)

/-- the parity count of entry `b` on a label -/
def phaseCount (b : Nat) (F : Nat → Bool) : Nat :=
  ∑ j ∈ Finset.range nU, ∑ i ∈ Finset.range W, ind (msk b j i && F (cb + i) && F (uB + j))

/-- the phase of entry `b` on a label -/
noncomputable def phasePhi (b : Nat) (F : Nat → Bool) : ℂ := (-1 : ℂ) ^ phaseCount msk W cb uB nU b F

variable {msk W cb uB nU}

theorem phasePhi_upd {b w : Nat} (F : Nat → Bool) (v : Bool) (h : ¬ phaseTgt W cb uB nU w) :
    phasePhi msk W cb uB nU b (update F w v) = phasePhi msk W cb uB nU b F := by
  unfold phasePhi phaseCount
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hj' := Finset.mem_range.mp hj
  have hi' := Finset.mem_range.mp hi
  rw [update_neq _ _ _ _ (fun e ↦ h (Or.inl ⟨by omega, by omega⟩)),
    update_neq _ _ _ _ (fun e ↦ h (Or.inr ⟨by omega, by omega⟩))]

theorem recAgree_upd {F G : Nat → Bool} {w : Nat} (v v' : Bool) (h : ¬ phaseTgt W cb uB nU w)
    (hFG : RecAgree W cb F G) : RecAgree W cb (update F w v) (update G w v') := by
  intro i hi
  rw [update_neq _ _ _ _ (fun e ↦ h (Or.inl ⟨by omega, by omega⟩)),
    update_neq _ _ _ _ (fun e ↦ h (Or.inl ⟨by omega, by omega⟩))]
  exact hFG i hi

/-- ★ the phase leaf on a pair whose records agree -/
theorem phaseLeaf_pair {c b : Nat} (hc : c < dim) (hct : ¬ phaseTgt W cb uB nU c)
    (hW : cb + W ≤ dim) (hU : uB + nU ≤ dim) (F G : Nat → Bool) (hFG : RecAgree W cb F G) :
    c_eval (phaseLeaf (dim := dim) msk W cb uB nU c b) (outerOf dim F G) =
      ((if F c then phasePhi msk W cb uB nU b F else 1) *
        star (if G c then phasePhi msk W cb uB nU b G else 1)) • outerOf dim F G := by
  have hrow : ∀ j, j < nU → ∀ a a' : Nat → Bool, RecAgree W cb a a' →
      c_eval (ascCom dim (fun i ↦ parCell dim (msk b j i) (cb + i) c (uB + j)) W)
        (outerOf dim a a') =
      ((-1 : ℂ) ^ (∑ i ∈ Finset.range W, ind (msk b j i && a (cb + i) && a c && a (uB + j))) *
        (-1 : ℂ) ^ (∑ i ∈ Finset.range W, ind (msk b j i && a' (cb + i) && a' c && a' (uB + j)))) •
        outerOf dim a a' := by
    intro j hj
    exact ascCom_sign dim _ (RecAgree W cb)
      (fun i a ↦ ind (msk b j i && a (cb + i) && a c && a (uB + j))) W
      (fun i hi a a' haa ↦ parCell_pair dim _ _ _ _ (by omega) hc (by omega)
        (fun e ↦ hct (Or.inr ⟨by omega, by omega⟩)) a a' (haa i hi))
  have hall := ascCom_sign dim _ (RecAgree W cb)
    (fun j a ↦ ∑ i ∈ Finset.range W, ind (msk b j i && a (cb + i) && a c && a (uB + j))) nU
    (fun j hj a a' haa ↦ hrow j hj a a' haa) F G hFG
  unfold phaseLeaf
  rw [comAsc_eq_ascCom, hall]
  congr 1
  have key : ∀ a : Nat → Bool, (-1 : ℂ) ^ (∑ j ∈ Finset.range nU, ∑ i ∈ Finset.range W,
      ind (msk b j i && a (cb + i) && a c && a (uB + j))) =
      if a c then phasePhi msk W cb uB nU b a else 1 := by
    intro a
    unfold phasePhi phaseCount
    cases hac : a c
    · simp [ind]
    · simp only [Bool.and_true, if_true]
  rw [key F, key G]
  congr 1
  split <;> simp [phasePhi, star_pow]

theorem phaseLeaf_xcov {c b w : Nat} (hc : c < dim) (hct : ¬ phaseTgt W cb uB nU c)
    (hU : uB + nU ≤ dim) (hw : w < dim) (hwt : ¬ phaseTgt W cb uB nU w)
    (hwc : w ≠ c) : XCov dim w (phaseLeaf (dim := dim) msk W cb uB nU c b) := by
  unfold phaseLeaf
  refine XCov_comAsc _ nU (fun j hj ↦ ?_)
  rw [← comAsc_eq_ascCom]
  refine XCov_comAsc _ W (fun i hi ↦ ?_)
  unfold parCell
  split
  · exact XCov_meas dim w _ _ _ (fun e ↦ hwt (Or.inl ⟨by omega, by omega⟩))
      (XCov_czCom hw hc (by omega) (fun e ↦ hct (Or.inr ⟨by omega, by omega⟩)) hwc
        (fun e ↦ hwt (Or.inr ⟨by omega, by omega⟩))) (XCov_skip dim w)
  · exact XCov_skip dim w

/-- ★★ **The split lookup with the phase leaf**: on a pair whose records agree, each label takes
the phase of the entry at its full address, and the lookup's records are a uniform mixture. -/
theorem phaseSplit_pair (aw : Nat → Nat) (anc : Nat) (recOf : Nat → Nat → Nat → Nat)
    (hW : cb + W ≤ dim) (hU : uB + nU ≤ dim) {D msb cbq : Nat}
    (Q1 : QGeom (dim := dim) aw anc recOf (phaseTgt W cb uB nU) D msb (2 ^ D) cbq)
    (Q2 : QGeom (dim := dim) aw anc recOf (phaseTgt W cb uB nU) D msb 0 (cbq + 2 ^ D - 1))
    (hdisj : ∀ w ∈ recsOf recOf D (2 ^ D) cbq, w ∉ recsOf recOf D 0 (cbq + 2 ^ D - 1))
    (F G : Nat → Bool) (hFG : RecAgree W cb F G)
    (hFa : ∀ j, j < D → F (anc + j) = false) (hGa : ∀ j, j < D → G (anc + j) = false)
    (hFr : ∀ w ∈ splitRecs recOf D cbq, F w = false) (hGr : ∀ w ∈ splitRecs recOf D cbq, G w = false) :
    c_eval (splitCom aw anc (phaseLeaf (dim := dim) msk W cb uB nU) recOf D msb cbq)
        (outerOf dim F G) =
      (1 / 2 : ℂ) ^ (2 ^ D - 1 + (2 ^ D - 1)) •
        ((phasePhi msk W cb uB nU (splitAddr aw D msb F) F *
          star (phasePhi msk W cb uB nU (splitAddr aw D msb G) G)) •
          mix dim (splitRecs recOf D cbq) (outerOf dim F G)) :=
  split_pair aw anc _ recOf (phaseTgt W cb uB nU)
    (fun _ _ _ hc hct hw hwt hwc ↦ phaseLeaf_xcov hc hct hU hw hwt hwc) (fun _ F ↦ F)
    (phasePhi msk W cb uB nU) (RecAgree W cb)
    (fun _ _ F G hFG hc hct ↦ by
      rw [phaseLeaf_pair hc hct hW hU F G hFG]
      simp only [ite_self])
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ F _ v h ↦ phasePhi_upd F v h)
    (fun _ _ _ v v' h hFG ↦ recAgree_upd v v' h hFG) (fun _ _ _ h ↦ ⟨h, h⟩) Q1 Q2 hdisj F G hFG
    hFa hGa hFr hGr

end PhaseLeaf

/-! ### The phase leaf as written: `for j < nU: when ⊕ i < W . (c[rec(i)] ∧ q): CZ(c, uB + j)` -/

open FormalRV.Shor.Program.GateLang in
open FormalRV.QParam (elabAt) in
set_option maxHeartbeats 4000000 in
/-- ★ the phase leaf's loop, elaborated at any argument expressions whose values are as stated,
lowers to `phaseLeaf` -/
theorem phaseLeaf_lower (genv : GadgetEnv) (dim g : Nat) (aenv : ArrEnv) (eenv venv : VarEnv)
    (bE nE recE loE hiE : GExpr) (q : GPred) (msk : Nat → Nat → Nat → Bool)
    (W cb uB nU c b : Nat)
    (hb : bE.eval eenv aenv = nU)
    (hW : ∀ j, nE.eval (("j", 0 + j) :: eenv) aenv = W)
    (hrec : ∀ j k, recE.eval (("i", k) :: ("j", 0 + j) :: eenv) aenv = cb + k)
    (hq : ∀ j k, q.eval (("i", k) :: ("j", 0 + j) :: eenv) aenv = msk b j k)
    (hlo : ∀ j, loE.eval (("j", 0 + j) :: eenv) aenv = c)
    (hhi : ∀ j, hiE.eval (("j", 0 + j) :: eenv) aenv = uB + j)
    (hkeep : FormalRV.QParam.parKeeps "i" (Circ.ctrl loE (Circ.Rz hiE (.lit 0))) = true) :
    (elabAt genv aenv (g + 4) eenv
        (Circ.forRange "j" (.lit 0) bE
          (Circ.cifPar "i" nE recE q (Circ.ctrl loE (Circ.Rz hiE (.lit 0)))))).toBaseCom
        aenv dim venv 0
      = some (phaseLeaf (dim := dim) msk W cb uB nU c b) := by
  rw [show g + 4 = (g + 3) + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hl0 : (GExpr.lit 0).eval eenv aenv = 0 := rfl
  rw [hl0, show bE.eval eenv aenv - 0 = nU by rw [hb, Nat.sub_zero], phaseLeaf]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun j _ ↦ ?_)
  rw [show g + 3 = (g + 2) + 1 from rfl,
    FormalRV.QParam.elab_cifPar_keep (genv := genv) (aenv := aenv) (f := g + 2)
      (env := ("j", 0 + j) :: eenv) hkeep]
  have hbody : elabAt genv aenv (g + 2) (("j", 0 + j) :: eenv)
      (Circ.ctrl loE (Circ.Rz hiE (.lit 0))) =
      Circ.ctrl (GExpr.lit c) (Circ.Rz (GExpr.lit (uB + j)) (GExpr.lit 0)) := by
    show Circ.ctrl (GExpr.lit (loE.eval (("j", 0 + j) :: eenv) aenv))
        (Circ.Rz (GExpr.lit (hiE.eval (("j", 0 + j) :: eenv) aenv)) (GExpr.lit 0)) = _
    rw [hlo, hhi]
  rw [hbody, FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_cifPar_foldl dim aenv venv 0
    "i" _ _ _ _ rfl (fun _ ↦ czCom dim c (uB + j))
    (fun k ↦ FormalRV.QParamSpec.BasisCZ.toBaseCom_cz dim c (uB + j) aenv _), ascCom_eq_foldl]
  congr 1
  have hWl : (GExpr.lit (nE.eval (("j", 0 + j) :: eenv) aenv)).eval venv aenv = W := hW j
  rw [hWl]
  refine List.foldl_ext _ _ _ (fun a k hk ↦ ?_)
  have hk' : k < W := List.mem_range.mp hk
  simp only [hW j] at *
  rw [FormalRV.QParam.parSel_read "i" _ hk', FormalRV.QParam.parTable_read "i" _ hk', hrec j k,
    hq j k, parCell]

#verify_clean phaseLeaf_lower
#verify_clean phaseLeaf_pair
#verify_clean phaseSplit_pair

end FormalRV.Audit.Shared.UnaryQROM
