import FormalRV.Descent.Passes.Noise.NoiseCount
import FormalRV.Descent.Passes.CliffordT.CliffordTDepth

/-!
# The logical steps of the Clifford+T policy, depth by depth

`ctPolicy` realises a request by a block of primitive-rotation templates.  A template's steps are
fixed by its rotation's depth `k` and sign:

* `k = 2` (the `S`-type gadget): a `|Y+>` preparation and two measurements — 3 steps charged `pL`;
* `k = 3` (the `T` injection): a `|T>` preparation (charged `pT`), two measurements and an
  `S`-type correction under a `when`, plus a second one when negative — 5 or 8 steps charged `pL`;
* `k ≤ 1`: a Pauli-frame update or nothing — no step.

`ctDepthL e`, `ctDepthT e` are the counts of the block for a request of depth `e`: the larger of
the two signs' words for `4 ≤ e ≤ 32`, the template for `e ≤ 3`, and nothing for a dropped
rotation.  `ctPolicy_within`: every block stays within them.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.CliffordT

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open FormalRV.Descent.Passes.CliffordTCerts
open FormalRV.Descent.Passes.ExactQuat
open FormalRV.Descent.Passes

/-- The `pL` steps of the template for a rotation of depth `k`. -/
def stepsL (k : Nat) (neg : Bool) : Nat :=
  if k = 2 then 3 else if k = 3 then (if neg then 8 else 5) else 0

/-- The `pT` steps of the template for a rotation of depth `k`. -/
def stepsT (k : Nat) : Nat := if k = 3 then 1 else 0

theorem tmplList_count (a b c : GExpr) (m : Nat → GExpr) (r : RotSym) :
    ((tmplList a b c m r).map countL).sum = stepsL (PrimitiveRotation.depth r) r.neg ∧
      ((tmplList a b c m r).map countT).sum = stepsT (PrimitiveRotation.depth r) := by
  unfold tmplList
  split
  · simp [stepsL, stepsT, countL, countT, *]
  · rename_i h
    simp only [NamedQuarterAllocation.instructions, h, stepsL, stepsT]
    cases r.neg <;> simp [countL, countT]
  · rename_i h
    simp only [NamedTAllocation.instructions, NamedQuarterAllocation.instructions, h, stepsL,
      stepsT]
    cases r.neg <;> simp [countL, countT, countL_seqAll, countT_seqAll]
  · rename_i h1 h2 h3
    constructor
    · simp only [stepsL]
      split_ifs <;> simp_all
    · simp only [stepsT]
      split_ifs <;> simp_all

theorem groundBlock_count (env : VarEnv) (ae : ArrEnv) (σ : Cursor) :
    ∀ (rs : List RotSym) (n mn : Nat),
      countL (QParamPPMAST.seqAll (groundBlock env ae σ n mn rs)) =
          (rs.map (fun r ↦ stepsL (PrimitiveRotation.depth r) r.neg)).sum ∧
        countT (QParamPPMAST.seqAll (groundBlock env ae σ n mn rs)) =
          (rs.map (fun r ↦ stepsT (PrimitiveRotation.depth r))).sum
  | [], _, _ => by simp [groundBlock, QParamPPMAST.seqAll, countL, countT]
  | r :: rs, n, mn => by
      simp only [groundBlock, countL_seqAll, countT_seqAll, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons]
      obtain ⟨h1, h2⟩ := tmplList_count (litE env ae (.add σ.anc (.lit n)))
        (litE env ae (.add (.add σ.anc (.lit n)) (.lit 1)))
        (litE env ae (.add (.add σ.anc (.lit n)) (.lit 2))) (gkeys env ae σ.recd mn)
        (groundRot env ae r)
      obtain ⟨t1, t2⟩ := groundBlock_count env ae σ rs (n + (select r).anc) (mn + (select r).recs)
      rw [countL_seqAll] at t1
      rw [countT_seqAll] at t2
      rw [h1, h2, t1, t2, groundRot_depth]
      exact ⟨rfl, rfl⟩

theorem blockBody_count (ae : ArrEnv) (rs : List RotSym) :
    countL (blockBody ae rs) = (rs.map (fun r ↦ stepsL (PrimitiveRotation.depth r) r.neg)).sum ∧
      countT (blockBody ae rs) = (rs.map (fun r ↦ stepsT (PrimitiveRotation.depth r))).sum :=
  groundBlock_count [] ae blockOrigin rs 0 0

/-- The `pL` steps of a word. -/
def wordL (w : WordCert) : Nat := (w.items.map (fun it ↦ stepsL it.k it.neg)).sum

/-- The `pT` steps of a word. -/
def wordT (w : WordCert) : Nat := (w.items.map (fun it ↦ stepsT it.k)).sum

/-- **The `pL` steps of the block for a request of depth `e`.** -/
def ctDepthL (e : Nat) : Nat :=
  if e ≤ 3 then max (stepsL e false) (stepsL e true)
  else max (((cert e false).map wordL).getD 0) (((cert e true).map wordL).getD 0)

/-- **The `pT` steps of the block for a request of depth `e`.** -/
def ctDepthT (e : Nat) : Nat :=
  if e ≤ 3 then stepsT e
  else max (((cert e false).map wordT).getD 0) (((cert e true).map wordT).getD 0)

theorem wordRots_count (w : WordCert) (f : PFactorS) (rest : List PFactorS) :
    ((wordRots w f rest).map (fun r ↦ stepsL (PrimitiveRotation.depth r) r.neg)).sum = wordL w ∧
      ((wordRots w f rest).map (fun r ↦ stepsT (PrimitiveRotation.depth r))).sum = wordT w := by
  simp only [wordRots, List.map_map, wordL, wordT]
  constructor <;> rfl

/-- **Every block of the Clifford+T policy stays within the depth tables.** -/
theorem ctPolicy_within (ae : ArrEnv) : PolicyWithin ae (ctPolicy ae) ctDepthL ctDepthT := by
  intro q b h
  unfold ctPolicy at h
  cases hm : mode q with
  | phase => rw [hm] at h; cases h; simp [countL, countT]
  | drop => rw [hm] at h; cases h; simp [countL, countT]
  | exact =>
    rw [hm] at h; cases h
    obtain ⟨c1, c2⟩ := blockBody_count ae [reqRot q]
    rw [c1, c2]
    unfold mode at hm
    cases hax : q.axis with
    | nil => rw [hax] at hm; simp at hm
    | cons f rest =>
      rw [hax] at hm
      cases hex : q.exp with
      | lit e =>
        rw [hex] at hm
        simp only at hm
        split at hm
        · rename_i he
          have hd : PrimitiveRotation.depth (reqRot q) = e := by
            simp [PrimitiveRotation.depth, reqRot, hex, nexpr_eval]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hd,
            nexpr_eval, ctDepthL, ctDepthT, ite_eq_left he]
          refine ⟨?_, le_rfl⟩
          cases (reqRot q).neg
          · exact le_max_left (stepsL e false) (stepsL e true)
          · exact le_max_right (stepsL e false) (stepsL e true)
        · split at hm <;> simp at hm
      | _ => rw [hex] at hm; simp at hm
  | word w f rest =>
    rw [hm] at h; cases h
    obtain ⟨c1, c2⟩ := blockBody_count ae (wordRots w f rest)
    obtain ⟨d1, d2⟩ := wordRots_count w f rest
    rw [c1, c2, d1, d2]
    obtain ⟨e, he, hc, -⟩ := mode_word hm
    have h3 : ¬ e ≤ 3 := by
      unfold mode at hm
      intro h3
      cases hax : q.axis with
      | nil => rw [hax] at hm; simp at hm
      | cons f' rest' =>
        rw [hax, he] at hm
        simp only [h3, ite_true] at hm
        simp at hm
    rw [he]
    simp only [nexpr_eval, ctDepthL, ctDepthT, ite_eq_right h3]
    cases hn : q.neg
    · rw [hn] at hc
      simp only [hc, Option.map_some, Option.getD_some]
      exact ⟨le_max_left _ _, le_max_left _ _⟩
    · rw [hn] at hc
      simp only [hc, Option.map_some, Option.getD_some]
      exact ⟨le_max_right _ _, le_max_right _ _⟩

#verify_clean ctPolicy_within

end FormalRV.Descent.Passes.CliffordT
