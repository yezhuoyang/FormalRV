import FormalRV.Audit.Semantic.Shared.Lookup.PhaseAction
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# A phase-free release loop followed by one record-parity phase command

This module proves the action, on basis pairs, of a release loop followed by one diagonal parity command.
Trip `i` of the loop `relLoop0` (cells `relCell0`) measures wire `pos i` in the `X` basis into the fresh
record `cb + i` and, on outcome `1`, flips the wire back; no trip applies a phase. A branch whose record
`cb + i` reads `1` keeps the sign of the measured bit (the signed mixture `pmix`), and `relLoop0_pair`
gives the loop's action. One diagonal command `Q` after the loop is read only from its action on word pairs
whose records agree (`pmix_phaseL`, `pmix_phase`). When `Q` multiplies the branch of record `cb + i` by the
sign of `β i`, and each position bit is `β i` of its word (`ParPair`), the signs cancel and the result is
the plain fair record mixture (`relLoopParL_pair`, `relLoopPar_pair`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GEWordContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.Basis (mix mix_nil mix_cons mix_append mix_xConj XCov XCov_useq XCov_meas XCov_skip XCov_H XCov_X xConj_comm)
open FormalRV.QParamSpec.Basis (xConj xConj_add xConj_smul)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (phAct phAct_off)
open Matrix

/-- one phase-free `X`-basis release of wire `q` into record `r` -/
noncomputable def relCell0 {dim : Nat} (q r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H q))
    (Com.useq (writeCell dim q r) (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip))

/-- `W` phase-free trips, trip `i` on wire `pos i` and record `cb + i` -/
noncomputable def relLoop0 {dim : Nat} (pos : Nat → Nat) (cb W : Nat) : BaseCom dim :=
  (List.range W).foldl (fun acc i ↦ Com.useq acc (relCell0 (pos i) (cb + i))) Com.cskip

/-! ### Record mixtures whose flipped branches carry signs -/

/-- the record mixture over `ws` whose branch with record `w` flipped carries the factor `s w` -/
noncomputable def pmix (dim : Nat) (s : Nat → ℂ) : List Nat → DensityMat dim → DensityMat dim
  | [], A => A
  | w :: t, A => pmix dim s t A + s w • xConj dim w (pmix dim s t A)

theorem pmix_nil (dim : Nat) (s : Nat → ℂ) (A : DensityMat dim) : pmix dim s [] A = A := rfl

theorem pmix_cons (dim : Nat) (s : Nat → ℂ) (w : Nat) (t : List Nat) (A : DensityMat dim) :
    pmix dim s (w :: t) A = pmix dim s t A + s w • xConj dim w (pmix dim s t A) := rfl

theorem pmix_append (dim : Nat) (s : Nat → ℂ) : ∀ (a b : List Nat) (A : DensityMat dim),
    pmix dim s (a ++ b) A = pmix dim s a (pmix dim s b A)
  | [], _, _ => rfl
  | w :: t, b, A => by rw [List.cons_append, pmix_cons, pmix_cons, pmix_append dim s t b]

theorem pmix_add (dim : Nat) (s : Nat → ℂ) : ∀ (ws : List Nat) (A B : DensityMat dim),
    pmix dim s ws (A + B) = pmix dim s ws A + pmix dim s ws B
  | [], _, _ => rfl
  | w :: t, A, B => by
      rw [pmix_cons, pmix_cons, pmix_cons, pmix_add dim s t, xConj_add, smul_add]
      abel

theorem pmix_smul (dim : Nat) (s : Nat → ℂ) : ∀ (ws : List Nat) (k : ℂ) (A : DensityMat dim),
    pmix dim s ws (k • A) = k • pmix dim s ws A
  | [], _, _ => rfl
  | w :: t, k, A => by
      rw [pmix_cons, pmix_cons, pmix_smul dim s t, xConj_smul, smul_add, smul_comm k (s w)]

theorem pmix_xConj (dim v : Nat) (s : Nat → ℂ) : ∀ (ws : List Nat) (A : DensityMat dim),
    xConj dim v (pmix dim s ws A) = pmix dim s ws (xConj dim v A)
  | [], _ => rfl
  | w :: t, A => by
      rw [pmix_cons, pmix_cons, xConj_add, xConj_smul, xConj_comm dim v w, pmix_xConj dim v s t]

/-- a channel blind to flips of the records passes through their signed mixture -/
theorem cEval_pmix (dim : Nat) (s : Nat → ℂ) (C : BaseCom dim) : ∀ (ws : List Nat)
    (A : DensityMat dim), (∀ w ∈ ws, XCov dim w C) →
      c_eval C (pmix dim s ws A) = pmix dim s ws (c_eval C A)
  | [], _, _ => rfl
  | w :: t, A, h => by
      rw [pmix_cons, pmix_cons, c_eval_add, c_eval_smul, h w List.mem_cons_self,
        cEval_pmix dim s C t A (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))]

/-! ### One trip and the loop -/

theorem relCell0_xcov {dim w q r : Nat} (hwq : w ≠ q) (hwr : w ≠ r) :
    XCov dim w (relCell0 q r) :=
  XCov_useq dim w _ _ (XCov_H dim w q hwq)
    (XCov_useq dim w _ _ (XCov_meas dim w q _ _ hwq (XCov_X dim w r hwr) (XCov_skip dim w))
      (XCov_meas dim w r _ _ hwr (XCov_X dim w q hwq) (XCov_skip dim w)))

/-- one phase-free trip: the bit is cleared, the record is fresh, and the branch with record
`1` carries the sign of the measured bit on both labels -/
theorem relCell0_pair {dim q r : Nat} (hq : q < dim) (hr : r < dim) (hqr : q ≠ r)
    (s : Nat → ℂ) (f g : Nat → Bool) (hfr : f r = false) (hgr : g r = false)
    (hs : s r = (if f q then -1 else 1) * (if g q then -1 else 1)) :
    c_eval (relCell0 q r) (outerOf dim f g) =
      (1 / 2 : ℂ) • pmix dim s [r] (outerOf dim (update f q false) (update g q false)) := by
  have hP : ∀ a b, c_eval (Com.cskip : BaseCom dim) (outerOf dim a b) =
      (((fun _ ↦ (1 : ℂ)) a) * star ((fun _ ↦ (1 : ℂ)) b)) • outerOf dim a b := by
    intro a b
    simp
  have h := FormalRV.QParamSpec.Hoare.phaseRelease_pair dim q r hq hr hqr Com.cskip
    (fun _ ↦ (1 : ℂ)) hP f g hfr hgr
  have e : c_eval (relCell0 q r) (outerOf dim f g) =
      c_eval (Com.useq (Com.embedU (BaseUCom.H q))
        (Com.useq (writeCell dim q r)
          (Com.meas r (Com.useq Com.cskip (Com.embedU (BaseUCom.X q))) Com.cskip)))
        (outerOf dim f g) := rfl
  have hf0 : (update f q false) r = false := by rw [update_neq _ _ _ _ (Ne.symm hqr)]; exact hfr
  have hg0 : (update g q false) r = false := by rw [update_neq _ _ _ _ (Ne.symm hqr)]; exact hgr
  rw [e, h, pmix_cons, pmix_nil, FormalRV.QParamSpec.Hoare.xConj_outerOf dim r hr, hf0, hg0,
    Bool.not_false, hs]
  have ef : update (update f q false) r false = update f q false := by
    simpa only [hf0] using! update_self (update f q false) r
  have eg : update (update g q false) r false = update g q false := by
    simpa only [hg0] using! update_self (update g q false) r
  rw [ef, eg, smul_add, smul_smul]
  congr 1
  congr 1
  simp only [star_one, mul_one]
  ring

/-- the loop's record wires -/
abbrev recs (cb W : Nat) : List Nat := (List.range W).map (fun j ↦ cb + j)

/-- **the phase-free loop on a basis pair**: every position wire cleared, and each record's
flipped branch carrying the signs of its trip's measured bits -/
theorem relLoop0_pair {dim : Nat} (pos : Nat → Nat) (cb W : Nat) (hcbd : cb + W ≤ dim)
    (hpos : ∀ i, i < W → pos i < cb)
    (hinj : ∀ i, i < W → ∀ j, j < W → pos i = pos j → i = j)
    (s : Nat → ℂ) (f g : Nat → Bool)
    (hs : ∀ i, i < W → s (cb + i) = (if f (pos i) then -1 else 1) * (if g (pos i) then -1 else 1))
    (hfr : ∀ i, i < W → f (cb + i) = false) (hgr : ∀ i, i < W → g (cb + i) = false) :
    c_eval (relLoop0 pos cb W : BaseCom dim) (outerOf dim f g) =
      (1 / 2 : ℂ) ^ W • pmix dim s (recs cb W) (outerOf dim (phAct pos W f) (phAct pos W g)) := by
  have key : ∀ k, k ≤ W → c_eval (relLoop0 pos cb k : BaseCom dim) (outerOf dim f g) =
      (1 / 2 : ℂ) ^ k • pmix dim s (recs cb k) (outerOf dim (phAct pos k f) (phAct pos k g)) := by
    intro k
    induction k with
    | zero => intro _; simp [relLoop0, recs, pmix_nil]; rfl
    | succ k ih =>
      intro hk
      have hkW : k < W := by omega
      have hpk := hpos k hkW
      have hstep : (relLoop0 pos cb (k + 1) : BaseCom dim) =
          Com.useq (relLoop0 pos cb k) (relCell0 (pos k) (cb + k)) := by
        simp only [relLoop0, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfuture (v : Nat → Bool) : phAct pos k v (pos k) = v (pos k) := by
        apply phAct_off
        intro j hj he
        have heq := hinj k hkW j (by omega) he
        omega
      have hrecord (v : Nat → Bool) : phAct pos k v (cb + k) = v (cb + k) := by
        apply phAct_off
        intro j hj
        have hpj := hpos j (by omega)
        omega
      have hcell : c_eval (relCell0 (pos k) (cb + k) : BaseCom dim)
          (outerOf dim (phAct pos k f) (phAct pos k g)) =
          (1 / 2 : ℂ) • pmix dim s [cb + k]
            (outerOf dim (phAct pos (k + 1) f) (phAct pos (k + 1) g)) :=
        relCell0_pair (by omega) (by omega) (by omega) s _ _
          ((hrecord f).trans (hfr k hkW)) ((hrecord g).trans (hgr k hkW))
          (by rw [hfuture, hfuture, hs k hkW])
      have hcov : ∀ w ∈ recs cb k, XCov dim w (relCell0 (pos k) (cb + k)) := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        have hj' := List.mem_range.mp hj
        exact relCell0_xcov (by omega) (by omega)
      rw [hstep, c_eval_useq, ih (by omega), c_eval_smul, cEval_pmix dim s _ _ _ hcov, hcell,
        pmix_smul, smul_smul]
      simp only [recs, List.range_succ, List.map_append, List.map_singleton, pmix_append,
        pow_succ]
  exact key W le_rfl

/-! ### The parity command after the loop -/

/-- a command read on pairs with equal records as a phase times a linear map `L` that commutes
with the records' flips (its own record mixture, say) turns the signed mixture into the plain one,
when its phase moves by the inverse of each record's sign -/
theorem pmix_phaseL {dim : Nat} (Q : BaseCom dim) (ω : (Nat → Bool) → ℂ) (s : Nat → ℂ)
    (R : (Nat → Bool) → (Nat → Bool) → Prop) (L : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (hQ : ∀ a b, R a b →
      c_eval Q (outerOf dim a b) = (ω a * star (ω b)) • L (outerOf dim a b)) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < dim) →
    (∀ w ∈ ws, ∀ ρ, L (xConj dim w ρ) = xConj dim w (L ρ)) →
    (∀ w ∈ ws, ∀ a b, R a b → R (update a w (!a w)) (update b w (!b w))) →
    (∀ w ∈ ws, ∀ a b, R a b →
      s w * (ω (update a w (!a w)) * star (ω (update b w (!b w)))) = ω a * star (ω b)) →
    ∀ a b, R a b →
      c_eval Q (pmix dim s ws (outerOf dim a b)) =
        (ω a * star (ω b)) • mix dim ws (L (outerOf dim a b))
  | [], _, _, _, _, a, b, hab => by rw [pmix_nil, mix_nil, hQ a b hab]
  | w :: t, hlt, hLw, hR, hsg, a, b, hab => by
      have ih := pmix_phaseL Q ω s R L hQ t (fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu))
        (fun u hu ↦ hLw u (List.mem_cons_of_mem _ hu)) (fun u hu ↦ hR u (List.mem_cons_of_mem _ hu))
        (fun u hu ↦ hsg u (List.mem_cons_of_mem _ hu))
      have hw := hlt w List.mem_cons_self
      rw [pmix_cons, pmix_xConj, FormalRV.QParamSpec.Hoare.xConj_outerOf dim w hw, c_eval_add,
        c_eval_smul, ih a b hab, ih _ _ (hR w List.mem_cons_self a b hab), smul_smul,
        hsg w List.mem_cons_self a b hab, mix_cons, ← mix_xConj, ← hLw w List.mem_cons_self,
        FormalRV.QParamSpec.Hoare.xConj_outerOf dim w hw, smul_add]

/-- a diagonal command read on pairs with equal records turns the signed mixture into the plain
one, when its phase moves by the inverse of each record's sign (`pmix_phaseL` at `L = id`) -/
theorem pmix_phase {dim : Nat} (Q : BaseCom dim) (ω : (Nat → Bool) → ℂ) (s : Nat → ℂ)
    (R : (Nat → Bool) → (Nat → Bool) → Prop)
    (hQ : ∀ a b, R a b → c_eval Q (outerOf dim a b) = (ω a * star (ω b)) • outerOf dim a b) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < dim) →
    (∀ w ∈ ws, ∀ a b, R a b → R (update a w (!a w)) (update b w (!b w))) →
    (∀ w ∈ ws, ∀ a b, R a b →
      s w * (ω (update a w (!a w)) * star (ω (update b w (!b w)))) = ω a * star (ω b)) →
    ∀ a b, R a b →
      c_eval Q (pmix dim s ws (outerOf dim a b)) = (ω a * star (ω b)) • mix dim ws (outerOf dim a b) :=
  fun ws hlt hR hsg a b hab ↦
    pmix_phaseL Q ω s R LinearMap.id (fun a b h ↦ hQ a b h) ws hlt (fun _ _ _ ↦ rfl) hR hsg a b hab

theorem sign_cancel (x y : Bool) (u v : ℂ) :
    ((if x then (-1 : ℂ) else 1) * (if y then -1 else 1)) *
      (((if x then -1 else 1) * u) * star ((if y then -1 else 1) * v)) = u * star v := by
  cases x <;> cases y <;> simp

/-- the signs the phase-free loop leaves on the branch of record `w` -/
def pairSign (pos : Nat → Nat) (cb : Nat) (f g : Nat → Bool) (w : Nat) : ℂ :=
  (if f (pos (w - cb)) then -1 else 1) * (if g (pos (w - cb)) then -1 else 1)

/-- the word pairs the parity command is read on: equal records, and the loop's parities -/
def ParPair (β : Nat → (Nat → Bool) → Bool) (cb W : Nat) (f g a b : Nat → Bool) : Prop :=
  (∀ j, j < W → a (cb + j) = b (cb + j)) ∧ (∀ i, i < W → β i a = β i f) ∧
    (∀ i, i < W → β i b = β i g)

/-- **the phase-free loop followed by a parity command with its own linear part, on a basis
pair**: the command `Q` read only on pairs with equal records, as a phase times a linear map `L`
that commutes with the loop records' flips (for instance the mixture of `Q`'s own records) -/
theorem relLoopParL_pair {dim : Nat} (Q : BaseCom dim) (ω : (Nat → Bool) → ℂ)
    (L : DensityMat dim →ₗ[ℂ] DensityMat dim) (C : (Nat → Bool) → Prop)
    (β : Nat → (Nat → Bool) → Bool) (pos : Nat → Nat) (cb W : Nat) (hcbd : cb + W ≤ dim)
    (hL : ∀ w ∈ recs cb W, ∀ ρ, L (xConj dim w ρ) = xConj dim w (L ρ))
    (hpos : ∀ i, i < W → pos i < cb)
    (hinj : ∀ i, i < W → ∀ j, j < W → pos i = pos j → i = j)
    (hC : ∀ j, j < W → ∀ a, C a → C (update a (cb + j) (!a (cb + j))))
    (hQ : ∀ a b, (∀ j, j < W → a (cb + j) = b (cb + j)) → C a → C b →
      c_eval Q (outerOf dim a b) = (ω a * star (ω b)) • L (outerOf dim a b))
    (hωf : ∀ j, j < W → ∀ a,
      ω (update a (cb + j) (!a (cb + j))) = (if β j a then -1 else 1) * ω a)
    (hω0 : ∀ a, (∀ j, j < W → a (cb + j) = false) → ω a = 1)
    (hβp : ∀ i, i < W → ∀ j, j < W → ∀ a v, β i (update a (pos j) v) = β i a)
    (hβr : ∀ i, i < W → ∀ j, j < W → ∀ a v, β i (update a (cb + j) v) = β i a)
    (f g : Nat → Bool) (hCf : C (phAct pos W f)) (hCg : C (phAct pos W g))
    (hfv : ∀ i, i < W → f (pos i) = β i f)
    (hgv : ∀ i, i < W → g (pos i) = β i g)
    (hfr : ∀ i, i < W → f (cb + i) = false) (hgr : ∀ i, i < W → g (cb + i) = false) :
    c_eval (Com.useq (relLoop0 pos cb W) Q) (outerOf dim f g) =
      (1 / 2 : ℂ) ^ W • mix dim (recs cb W) (L (outerOf dim (phAct pos W f) (phAct pos W g))) := by
  have hs : ∀ i, i < W → pairSign pos cb f g (cb + i) =
      (if f (pos i) then -1 else 1) * (if g (pos i) then -1 else 1) := by
    intro i _
    rw [pairSign, Nat.add_sub_cancel_left]
  have hβact : ∀ i, i < W → ∀ (v : Nat → Bool) n, n ≤ W → β i (phAct pos n v) = β i v := by
    intro i hi v n hn
    induction n with
    | zero => rfl
    | succ m ih =>
      show β i (update (phAct pos m v) (pos m) false) = _
      rw [hβp i hi m (by omega), ih (by omega)]
  have hrec : ∀ (v : Nat → Bool) j, j < W → phAct pos W v (cb + j) = v (cb + j) := by
    intro v j hj
    apply phAct_off
    intro m hm
    have := hpos m hm
    omega
  have hRflip : ∀ w ∈ recs cb W, ∀ a b, (ParPair β cb W f g a b ∧ C a ∧ C b) →
      (ParPair β cb W f g (update a w (!a w)) (update b w (!b w)) ∧
        C (update a w (!a w)) ∧ C (update b w (!b w))) := by
    rintro w hw a b ⟨hab, hCa, hCb⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hj' := List.mem_range.mp hj
    refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩, hC j hj' a hCa, hC j hj' b hCb⟩
    · by_cases he : i = j
      · subst he; simp [hab.1 i hi]
      · rw [update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by omega)]
        exact hab.1 i hi
    · rw [hβr i hi j hj']; exact hab.2.1 i hi
    · rw [hβr i hi j hj']; exact hab.2.2 i hi
  have hsign : ∀ w ∈ recs cb W, ∀ a b, (ParPair β cb W f g a b ∧ C a ∧ C b) →
      pairSign pos cb f g w * (ω (update a w (!a w)) * star (ω (update b w (!b w)))) =
        ω a * star (ω b) := by
    rintro w hw a b ⟨hab, -, -⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hj' := List.mem_range.mp hj
    rw [hωf j hj' a, hωf j hj' b, hs j hj', hfv j hj', hgv j hj', hab.2.1 j hj', hab.2.2 j hj']
    exact sign_cancel _ _ _ _
  have hlt : ∀ w ∈ recs cb W, w < dim := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hj
    omega
  have h0 : ParPair β cb W f g (phAct pos W f) (phAct pos W g) ∧ C (phAct pos W f) ∧
      C (phAct pos W g) :=
    ⟨⟨fun j hj ↦ by rw [hrec f j hj, hrec g j hj, hfr j hj, hgr j hj],
      fun i hi ↦ hβact i hi f W le_rfl, fun i hi ↦ hβact i hi g W le_rfl⟩, hCf, hCg⟩
  rw [c_eval_useq, relLoop0_pair pos cb W hcbd hpos hinj (pairSign pos cb f g) f g hs hfr hgr,
    c_eval_smul, pmix_phaseL Q ω (pairSign pos cb f g)
      (fun a b ↦ ParPair β cb W f g a b ∧ C a ∧ C b) L
      (fun a b hab ↦ hQ a b hab.1.1 hab.2.1 hab.2.2) (recs cb W) hlt hL hRflip hsign _ _ h0,
    hω0 _ (fun j hj ↦ by rw [hrec f j hj, hfr j hj]),
    hω0 _ (fun j hj ↦ by rw [hrec g j hj, hgr j hj]), star_one, mul_one, one_smul]

/-- **the phase-free loop followed by the parity command, on a basis pair**: the same fair
record mixture as `relLoop_pair`, the command `Q` read only on pairs with equal records
(`relLoopParL_pair` at `L = id`) -/
theorem relLoopPar_pair {dim : Nat} (Q : BaseCom dim) (ω : (Nat → Bool) → ℂ)
    (β : Nat → (Nat → Bool) → Bool) (pos : Nat → Nat) (cb W : Nat) (hcbd : cb + W ≤ dim)
    (hpos : ∀ i, i < W → pos i < cb)
    (hinj : ∀ i, i < W → ∀ j, j < W → pos i = pos j → i = j)
    (hQ : ∀ a b, (∀ j, j < W → a (cb + j) = b (cb + j)) →
      c_eval Q (outerOf dim a b) = (ω a * star (ω b)) • outerOf dim a b)
    (hωf : ∀ j, j < W → ∀ a,
      ω (update a (cb + j) (!a (cb + j))) = (if β j a then -1 else 1) * ω a)
    (hω0 : ∀ a, (∀ j, j < W → a (cb + j) = false) → ω a = 1)
    (hβp : ∀ i, i < W → ∀ j, j < W → ∀ a v, β i (update a (pos j) v) = β i a)
    (hβr : ∀ i, i < W → ∀ j, j < W → ∀ a v, β i (update a (cb + j) v) = β i a)
    (f g : Nat → Bool) (hfv : ∀ i, i < W → f (pos i) = β i f)
    (hgv : ∀ i, i < W → g (pos i) = β i g)
    (hfr : ∀ i, i < W → f (cb + i) = false) (hgr : ∀ i, i < W → g (cb + i) = false) :
    c_eval (Com.useq (relLoop0 pos cb W) Q) (outerOf dim f g) =
      (1 / 2 : ℂ) ^ W • mix dim (recs cb W) (outerOf dim (phAct pos W f) (phAct pos W g)) :=
  relLoopParL_pair Q ω LinearMap.id (fun _ ↦ True) β pos cb W hcbd (fun _ _ _ ↦ rfl) hpos hinj
    (fun _ _ _ _ ↦ trivial) (fun a b h _ _ ↦ hQ a b h) hωf hω0 hβp hβr f g trivial trivial hfv hgv
    hfr hgr

#verify_clean relLoop0_pair
#verify_clean pmix_phaseL
#verify_clean pmix_phase
#verify_clean relLoopParL_pair
#verify_clean relLoopPar_pair

end GEWordContract
