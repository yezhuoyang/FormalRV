/-
  FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff — THE HYBRID AGREE-OFF ENGINE for FoldTightAgreeOff.
  ════════════════════════════════════════════════════════════════════════════════════════════════════

  CONTEXT.  `EHFoldTightPmDist.pmDist_tight_of_union_agree_off` is the tight bound's analytic engine: it
  needs the FINAL fold state and the final ideal state to AGREE off a union of per-pass bad sets.  The
  loose triangle bound (`EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul_pmDist_le`) deliberately AVOIDS
  forming that final-state agree-off (it sums per-pass distances via unitary invariance instead).  This
  file supplies the missing feeder for the AGREE-OFF half, abstractly and reusably.

  ────────────────────────────────────────────────────────────────────────────────────────────────────
  ★ WHY THIS IS NOW TRACTABLE (STEP-0 verdict, CORRECTED 2026-07-14).  A prior STEP-0 pass claimed the
  blocker was "the passes are permutation gates — only `_wellTyped ⇒ unitary` exists, and a unitary
  SPREADS support".  That is WRONG: the repo ALREADY has the full permutation-gate machinery —
    • `Gate.Spec.UCEvalBridge.gateToPerm  g dim hwt : Equiv.Perm (Fin (2^dim))`,
    • `uc_eval_basis_agree`   :  `uc_eval(toUCom g)·basis i = basis (gateToPerm g … i)`,
    • `uc_eval_eq_permState`  :  `uc_eval(toUCom g)·s = permState (gateToPerm g …).symm s`,
    • `InPlaceComposedMass.bornWeightOn_permState_symm` : the pushforward mass identity.
  So each classical-reversible pass acts as a `permState` of a genuine `Equiv.Perm`, and a permutation
  does NOT spread support — it RELOCATES a bad set bijectively.  That reduces the fold-level agree-off to
  a clean HYBRID TELESCOPING, proved here with no gate specifics.

  ────────────────────────────────────────────────────────────────────────────────────────────────────
  ★ WHAT THIS FILE PROVES (kernel-clean, gate-agnostic).
    • `physFold perms t` — the physical fold as the outer-to-inner composition of `permState (perms k)`,
      `k = 0 … t-1` (matching `ehWindowInPlaceReducedFoldAtMul_uc_eval_succ`'s orientation).
    • `accBad perms bad t` — the accumulated bad set: at each pass the running bad set is PUSHED FORWARD
      through the new pass's permutation (`.image (perms k).symm`) and unioned with the new pass bad set.
    • `hybrid_agree_off` — THE ENGINE: if each pass `permState (perms k)` applied to the ideal
      intermediate `ideal k` agrees with `ideal (k+1)` OFF `bad k`, then `physFold perms t (ideal 0)`
      agrees with `ideal t` OFF `accBad perms bad t`.  Pure induction; each step pushes the accumulated
      agree-off through the new permutation (permutations preserve agree-off, moving `B ↦ σ⁻¹ B`) and
      composes with the new per-pass agreement.
    • `hybrid_pmDist_le` — feeds the engine into `pmDist_le_of_agree_off`, giving
      `pmDist (physFold …) (ideal t) ≤ √(4·W)` from the AGREE-OFF (discharged) plus two FINAL-state mass
      bounds on `accBad`.
    • §3 NORM-COLLAPSE — `physFold_bornWeightOn_univ` (each pass is a `permState` isometry on total Born
      weight) + `bornWeightOn_eq_of_agree_off_of_univ_eq` (agree-off + equal total norm ⇒ equal mass on the
      bad set) ⇒ `hybrid_pmDist_le_of_ideal_mass`: the TWO mass obligations collapse to ONE — the ideal
      mass `hm2` plus the ideal norm's residue-invariance `hnorm_ideal : ‖ideal 0‖² = ‖ideal t‖²`.
    • §5 TERMINUS — `accBad_eq_biUnion_relocTo` decomposes `accBad` into the per-pass relocated bad sets
      (`relocTo`); `bornWeightOn_accBad_le_of_noCompounding` PROVES the SUBADDITIVE COMPOSITION (per-pass
      deviation `≤ cε` ⇒ total `≤ t·cε`) — this is gidney2019 Thm 2.13's actual content.
      `foldTight_pmDist_le_of_noCompounding` : `pmDist (physFold …) (ideal t) ≤ 2·√(t·cε)` (the TIGHT
      √-of-sum form) modulo the ONE named obligation `NoCompoundingWraps`.

  ────────────────────────────────────────────────────────────────────────────────────────────────────
  ★ HOW `FoldTightAgreeOff` REDUCES — and the ONE remaining paper-faithful obligation (STEP-0 verdict).
    Instantiate `perms k := (gateToPerm (ehWindowInPlaceReducedAtMul … k) …).symm` (so
    `permState (perms k) = uc_eval(pass_k)·` via `uc_eval_eq_permState`), `ideal k := foldIdealStateAtMul
    … k`, `bad k := the pass-k wrap set (jointWrapBad2 image)`, `cε := 2·mulNumWin/2^cm`, `t := nY+nX`.
    Then the concrete glue is: `hstep` = the RAW per-pass agreement `EHMulTwoCoset.
    ehWindowInPlaceReducedAtMul_onePass_twoCoset_offBad_univ` ∘ `foldIdealStateAtMul_onePass`;
    `hnorm_ideal` = `foldIdealStateAtMul` norm residue-invariance (coset-band norm is residue-independent).
    The ONE carried obligation is `NoCompoundingWraps`: each per-pass wrap set, relocated to the FINAL frame,
    still carries Born weight `≤ cε`.  In the NATURAL frame this IS proven
    (`idealDataBandTwoAtMul_…mass_le_R`); the final-frame transport is gidney2019 Thm 2.13's
    frame-preservation — the coset padding is CARRIED (not re-randomized), so a high-offset element can wrap
    at several passes, and the deviation composes subadditively (PROVEN here) ONLY under frame-preservation,
    which gidney2019 ASSUMES and does not prove and which GE2021 delegates.  So `FoldTightAgreeOff` is CLOSED
    modulo this ONE paper-faithful obligation (parallel to the paper's own delegation), NOT faked.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.GidneyInPlace.Deviation.Engine.PmDistLocalDeviation
import FormalRV.Shor.GidneyInPlace.Primitives.Def.ApproxOp
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightPmDist
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff

open scoped BigOperators
open FormalRV.SQIRPort (QState)
open FormalRV.Shor.Approx (pmDist)
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Shor.GidneyInPlace.PmDistLocalDeviation (pmDist_le_of_agree_off)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)

variable {dim : Nat}

/-- The PHYSICAL fold operator: compose `permState (perms k)` for `k = 0 … t-1`, applying `perms 0`
    innermost and `perms (t-1)` outermost — matching
    `uc_eval(fold_{t+1})·s = uc_eval(pass_t)·(uc_eval(fold_t)·s)`. -/
noncomputable def physFold (perms : Nat → Equiv.Perm (Fin dim)) : Nat → QState dim → QState dim
  | 0,     s => s
  | (k+1), s => permState (perms k) (physFold perms k s)

/-- The accumulated bad set after `t` passes: at each step, the previously-accumulated bad set is pushed
    forward through the new pass's permutation (`.image (perms k).symm`) and unioned with the new pass's
    bad set. -/
noncomputable def accBad (perms : Nat → Equiv.Perm (Fin dim)) (bad : Nat → Finset (Fin dim)) :
    Nat → Finset (Fin dim)
  | 0     => ∅
  | (k+1) => (accBad perms bad k).image (perms k).symm ∪ bad k

@[simp] theorem physFold_zero (perms : Nat → Equiv.Perm (Fin dim)) (s : QState dim) :
    physFold perms 0 s = s := rfl

theorem physFold_succ (perms : Nat → Equiv.Perm (Fin dim)) (k : Nat) (s : QState dim) :
    physFold perms (k + 1) s = permState (perms k) (physFold perms k s) := rfl

theorem accBad_succ (perms : Nat → Equiv.Perm (Fin dim)) (bad : Nat → Finset (Fin dim)) (k : Nat) :
    accBad perms bad (k + 1) = (accBad perms bad k).image (perms k).symm ∪ bad k := rfl

/-- Membership pushforward: `i ∉ B.image σ.symm ↔ σ i ∉ B`. -/
theorem not_mem_image_symm {B : Finset (Fin dim)} {σ : Equiv.Perm (Fin dim)} {i : Fin dim} :
    i ∉ B.image (σ.symm) ↔ σ i ∉ B := by
  classical
  constructor
  · intro h hmem
    exact h (Finset.mem_image.mpr ⟨σ i, hmem, σ.symm_apply_apply i⟩)
  · intro h hmem
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
    apply h
    have hij : σ i = j := by rw [← hji]; exact σ.apply_symm_apply j
    rw [hij]; exact hj

/-- **★★★ THE HYBRID AGREE-OFF ENGINE.**  If each pass `permState (perms k)` applied to the ideal
    intermediate `ideal k` agrees with the next ideal `ideal (k+1)` OFF the per-pass bad set `bad k`,
    then the full physical fold applied to `ideal 0` agrees with `ideal t` OFF the accumulated bad set
    `accBad perms bad t`.

    This is the AGREE-OFF half of `FoldTightAgreeOff`, proved purely from the permutation structure:
    each induction step pushes the accumulated agree-off through the new pass's permutation
    (`not_mem_image_symm`) and composes with the new per-pass agreement `hstep`. -/
theorem hybrid_agree_off (perms : Nat → Equiv.Perm (Fin dim))
    (ideal : Nat → QState dim) (bad : Nat → Finset (Fin dim)) (t : Nat)
    (hstep : ∀ k, k < t → ∀ i, i ∉ bad k → permState (perms k) (ideal k) i 0 = ideal (k + 1) i 0) :
    ∀ i, i ∉ accBad perms bad t → physFold perms t (ideal 0) i 0 = ideal t i 0 := by
  induction t with
  | zero => intro i _; rfl
  | succ n ih =>
      intro i hi
      rw [accBad_succ] at hi
      simp only [Finset.mem_union, not_or] at hi
      obtain ⟨hi1, hi2⟩ := hi
      have hni : (perms n) i ∉ accBad perms bad n := (not_mem_image_symm).mp hi1
      rw [physFold_succ]
      show physFold perms n (ideal 0) ((perms n) i) 0 = ideal (n + 1) i 0
      rw [ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk)) ((perms n) i) hni]
      show permState (perms n) (ideal n) i 0 = ideal (n + 1) i 0
      exact hstep n (Nat.lt_succ_self n) i hi2

/-- **★ The hybrid TIGHT pmDist bound.**  Feeds the agree-off engine into `pmDist_le_of_agree_off`:
    the AGREE-OFF is DISCHARGED (`hybrid_agree_off`), leaving only the two FINAL-state Born-weight
    bounds on the accumulated bad set (`hm1` physical, `hm2` ideal) as the remaining obligation.
    Conclusion is the tight `√(4·W)` form — a SINGLE deviation application, not a per-pass triangle. -/
theorem hybrid_pmDist_le (perms : Nat → Equiv.Perm (Fin dim))
    (ideal : Nat → QState dim) (bad : Nat → Finset (Fin dim)) (t : Nat) (W : ℝ)
    (hstep : ∀ k, k < t → ∀ i, i ∉ bad k → permState (perms k) (ideal k) i 0 = ideal (k + 1) i 0)
    (hm1 : bornWeightOn (physFold perms t (ideal 0)) (accBad perms bad t) ≤ W)
    (hm2 : bornWeightOn (ideal t) (accBad perms bad t) ≤ W) :
    pmDist (physFold perms t (ideal 0)) (ideal t) ≤ Real.sqrt (4 * W) :=
  pmDist_le_of_agree_off _ _ (accBad perms bad t) W
    (hybrid_agree_off perms ideal bad t hstep) hm1 hm2

/-! ## §3. Norm-preservation collapse — the two mass obligations reduce to ONE (STEP-0 #1). -/

/-- Total Born weight splits over a set and its complement. -/
theorem bornWeightOn_add_compl (s : QState dim) (B : Finset (Fin dim)) :
    bornWeightOn s B + bornWeightOn s Bᶜ = bornWeightOn s Finset.univ := by
  classical
  unfold bornWeightOn
  exact Finset.sum_add_sum_compl B _

/-- Two states that AGREE off `B` carry equal Born weight on `Bᶜ` (they are literally equal there). -/
theorem bornWeightOn_compl_eq_of_agree_off (s₁ s₂ : QState dim) (B : Finset (Fin dim))
    (hagree : ∀ i, i ∉ B → s₁ i 0 = s₂ i 0) :
    bornWeightOn s₁ Bᶜ = bornWeightOn s₂ Bᶜ := by
  classical
  unfold bornWeightOn
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_compl] at hi
  rw [hagree i hi]

/-- **★ Agree-off + equal total Born weight ⇒ equal Born weight ON the bad set.**  This is the collapse
    that makes the physical and ideal final-state masses on `accBad` EQUAL (STEP-0 #1). -/
theorem bornWeightOn_eq_of_agree_off_of_univ_eq (s₁ s₂ : QState dim) (B : Finset (Fin dim))
    (hagree : ∀ i, i ∉ B → s₁ i 0 = s₂ i 0)
    (hnorm : bornWeightOn s₁ Finset.univ = bornWeightOn s₂ Finset.univ) :
    bornWeightOn s₁ B = bornWeightOn s₂ B := by
  have h1 := bornWeightOn_add_compl s₁ B
  have h2 := bornWeightOn_add_compl s₂ B
  have hc := bornWeightOn_compl_eq_of_agree_off s₁ s₂ B hagree
  linarith

/-- A single `permState` preserves TOTAL Born weight (reindexing the full sum by the permutation). -/
theorem bornWeightOn_permState_univ (σ : Equiv.Perm (Fin dim)) (s : QState dim) :
    bornWeightOn (permState σ s) Finset.univ = bornWeightOn s Finset.univ := by
  unfold bornWeightOn
  exact Equiv.sum_comp σ (fun j => Complex.normSq (s j 0))

/-- The physical fold preserves TOTAL Born weight (each pass is a `permState` isometry). -/
theorem physFold_bornWeightOn_univ (perms : Nat → Equiv.Perm (Fin dim)) (t : Nat) (s : QState dim) :
    bornWeightOn (physFold perms t s) Finset.univ = bornWeightOn s Finset.univ := by
  induction t with
  | zero => rfl
  | succ n ih => rw [physFold_succ, bornWeightOn_permState_univ, ih]

/-- **★★ The hybrid TIGHT pmDist bound — SINGLE-mass form (STEP-0 #1 payoff).**  Collapses the two mass
    obligations of `hybrid_pmDist_le` to ONE, via norm preservation: it needs only the IDEAL final-state
    Born weight on `accBad` (`hm2`) plus the residue-invariance of the ideal total norm
    (`hnorm_ideal : ‖ideal 0‖² = ‖ideal t‖²`).  The physical-side mass is then EQUAL to the ideal one
    (both final states agree off `accBad` and — since the physical fold is a permutation of `ideal 0` —
    have equal total norm).  This halves the concrete `FoldTightAgreeOff` residual. -/
theorem hybrid_pmDist_le_of_ideal_mass (perms : Nat → Equiv.Perm (Fin dim))
    (ideal : Nat → QState dim) (bad : Nat → Finset (Fin dim)) (t : Nat) (W : ℝ)
    (hstep : ∀ k, k < t → ∀ i, i ∉ bad k → permState (perms k) (ideal k) i 0 = ideal (k + 1) i 0)
    (hnorm_ideal : bornWeightOn (ideal 0) Finset.univ = bornWeightOn (ideal t) Finset.univ)
    (hm2 : bornWeightOn (ideal t) (accBad perms bad t) ≤ W) :
    pmDist (physFold perms t (ideal 0)) (ideal t) ≤ Real.sqrt (4 * W) := by
  have hnorm : bornWeightOn (physFold perms t (ideal 0)) Finset.univ
      = bornWeightOn (ideal t) Finset.univ := by
    rw [physFold_bornWeightOn_univ]; exact hnorm_ideal
  have hm1 : bornWeightOn (physFold perms t (ideal 0)) (accBad perms bad t)
      = bornWeightOn (ideal t) (accBad perms bad t) :=
    bornWeightOn_eq_of_agree_off_of_univ_eq _ _ _ (hybrid_agree_off perms ideal bad t hstep) hnorm
  exact hybrid_pmDist_le perms ideal bad t W hstep (by rw [hm1]; exact hm2) hm2

/-! ## §4. Accumulated-bad-set mass subadditivity (per-pass reduction of the remaining `hm2`). -/

/-- **★ Accumulated-bad-set mass subadditivity (single-step form).**  One unfolding of the `accBad`
    recursion under Born weight: the mass on `accBad (k+1)` is at most the mass on the pushed-forward
    running set plus the mass on the new pass's bad set.  This is the induction rung for reducing the
    `hm1`/`hm2` obligations of `hybrid_pmDist_le` to per-pass masses (the full reduction additionally
    needs the pushforward identity `bornWeightOn_permState_symm` + the ideal/physical divergence
    coupling — see header). -/
theorem bornWeightOn_accBad_succ_le (perms : Nat → Equiv.Perm (Fin dim)) (bad : Nat → Finset (Fin dim))
    (s : QState dim) (k : Nat) :
    bornWeightOn s (accBad perms bad (k + 1))
      ≤ bornWeightOn s ((accBad perms bad k).image (perms k).symm) + bornWeightOn s (bad k) := by
  rw [accBad_succ]
  exact EHFoldTightPmDist.bornWeightOn_union_le s _ _

/-! ## §5. Per-pass decomposition of `accBad` + the `NoCompoundingWraps` terminus (gidney2019 Thm 2.13).

  The subadditive composition of per-pass deviations — gidney2019 Thm 2.13's actual content — is PROVEN here
  (`accBad_eq_biUnion_relocTo` + `bornWeightOn_biUnion_le`).  What remains carried is EXACTLY the per-operation
  frame-preserved deviation `NoCompoundingWraps`: each per-pass wrap set, relocated to the final frame, still
  carries Born weight `≤ cε`.  In the natural frame this is PROVEN (`idealDataBandTwoAtMul_…mass_le_R`); the
  final-frame transport is gidney2019's frame-preservation assumption (the encoding frame survives the
  intervening passes) — the coset padding is CARRIED, not re-randomized, so a high-offset element can wrap at
  several passes; the deviation still composes subadditively ONLY under this frame-preservation, which
  gidney2019 assumes and does not prove and which GE2021 delegates.  Carried as a NAMED obligation (no free
  instance), mirroring `CosetDeviationBound` / `RunwayWrapDeviation`. -/

/-- `relocTo perms bad j t` = the pass-`j` bad set `bad j` RELOCATED to frame `t`: it applies
    `.image (perms m).symm` for every LATER pass `m = j+1 … t-1` (exactly how `bad j` is pushed forward by
    the `accBad` recursion).  `= ∅` for `t ≤ j` (does not exist yet); `= bad j` at `t = j+1`. -/
noncomputable def relocTo (perms : Nat → Equiv.Perm (Fin dim)) (bad : Nat → Finset (Fin dim)) (j : Nat) :
    Nat → Finset (Fin dim)
  | 0       => ∅
  | (m + 1) => if j < m then (relocTo perms bad j m).image (perms m).symm
               else if j = m then bad j else ∅

theorem relocTo_self (perms : Nat → Equiv.Perm (Fin dim)) (bad : Nat → Finset (Fin dim)) (j : Nat) :
    relocTo perms bad j (j + 1) = bad j := by
  simp only [relocTo, lt_irrefl, if_false, if_true]

theorem relocTo_succ_of_lt (perms : Nat → Equiv.Perm (Fin dim)) (bad : Nat → Finset (Fin dim))
    (j m : Nat) (h : j < m) :
    relocTo perms bad j (m + 1) = (relocTo perms bad j m).image (perms m).symm := by
  simp only [relocTo, h, if_true]

/-- **★ `accBad` decomposes as the biUnion of the per-pass relocated bad sets.**  This is the structural
    bridge that turns the accumulated-bad recursion into a per-pass union for subadditivity. -/
theorem accBad_eq_biUnion_relocTo (perms : Nat → Equiv.Perm (Fin dim)) (bad : Nat → Finset (Fin dim))
    (t : Nat) :
    accBad perms bad t = (Finset.range t).biUnion (fun j => relocTo perms bad j t) := by
  classical
  induction t with
  | zero => simp [accBad]
  | succ n ih =>
      have hcomp : (Finset.range n).biUnion (fun j => (relocTo perms bad j n).image (perms n).symm)
          = (Finset.range n).biUnion (fun j => relocTo perms bad j (n + 1)) :=
        Finset.biUnion_congr rfl (fun j hj =>
          (relocTo_succ_of_lt perms bad j n (Finset.mem_range.mp hj)).symm)
      rw [accBad_succ, ih, Finset.biUnion_image, hcomp, Finset.range_add_one, Finset.biUnion_insert,
          relocTo_self]
      exact Finset.union_comm _ _

/-- **The `NoCompoundingWraps` obligation** (gidney2019, Thm 2.13's frame-preservation).  Each per-pass wrap
    set, relocated to the FINAL frame `t`, still carries Born weight `≤ cε` under the final ideal state.
    This is the per-operation deviation `idealDataBandTwoAtMul_…mass_le_R` (PROVEN in the natural frame)
    TRANSPORTED to the final frame; the transport is the paper's outsourced frame-preservation assumption.
    Carried as a named obligation with NO free instance (like `CosetDeviationBound`/`RunwayWrapDeviation`). -/
def NoCompoundingWraps (perms : Nat → Equiv.Perm (Fin dim)) (ideal : Nat → QState dim)
    (bad : Nat → Finset (Fin dim)) (t : Nat) (cε : ℝ) : Prop :=
  ∀ k, k < t → bornWeightOn (ideal t) (relocTo perms bad k t) ≤ cε

/-- **★ Subadditive composition (gidney2019 Thm 2.13, PROVEN).**  Under `NoCompoundingWraps` (per-pass
    final-frame deviation `≤ cε`), the total ideal Born weight on `accBad` is `≤ t·cε`. -/
theorem bornWeightOn_accBad_le_of_noCompounding (perms : Nat → Equiv.Perm (Fin dim))
    (ideal : Nat → QState dim) (bad : Nat → Finset (Fin dim)) (t : Nat) (cε : ℝ)
    (hnc : NoCompoundingWraps perms ideal bad t cε) :
    bornWeightOn (ideal t) (accBad perms bad t) ≤ (t : ℝ) * cε := by
  classical
  rw [accBad_eq_biUnion_relocTo]
  calc bornWeightOn (ideal t) ((Finset.range t).biUnion (fun j => relocTo perms bad j t))
      ≤ ∑ k ∈ Finset.range t, bornWeightOn (ideal t) (relocTo perms bad k t) :=
        EHFoldTightPmDist.bornWeightOn_biUnion_le _ _ _
    _ ≤ ∑ _k ∈ Finset.range t, cε :=
        Finset.sum_le_sum (fun k hk => hnc k (Finset.mem_range.mp hk))
    _ = (t : ℝ) * cε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **★★★ FoldTightAgreeOff — the tight pmDist bound, CLOSED MODULO the one paper-faithful obligation
    `NoCompoundingWraps` (gidney2019 Thm 2.13).**  The AGREE-OFF (hybrid telescoping, `hybrid_agree_off`) and
    the norm-collapse (physical mass = ideal mass, `hybrid_pmDist_le_of_ideal_mass`) are PROVEN; the
    subadditive composition of the per-pass deviations is PROVEN
    (`bornWeightOn_accBad_le_of_noCompounding`).  What remains is EXACTLY the per-operation frame-preserved
    deviation `NoCompoundingWraps` — the assumption GE2021 delegates to gidney2019.  Conclusion is the TIGHT
    `2·√(t·cε)` form (√ of the SUM, not a sum of √), which — instantiated at `t = nY+nX`,
    `cε = 2·mulNumWin/2^cm` — is exactly the bound `EHResourceSeparatingMass.hdev_tight_ge2021_clears`
    consumes to clear `hdev` at GE2021's exact `cm ≈ 43.6`. -/
theorem foldTight_pmDist_le_of_noCompounding (perms : Nat → Equiv.Perm (Fin dim))
    (ideal : Nat → QState dim) (bad : Nat → Finset (Fin dim)) (t : Nat) (cε : ℝ)
    (hstep : ∀ k, k < t → ∀ i, i ∉ bad k → permState (perms k) (ideal k) i 0 = ideal (k + 1) i 0)
    (hnorm_ideal : bornWeightOn (ideal 0) Finset.univ = bornWeightOn (ideal t) Finset.univ)
    (hnc : NoCompoundingWraps perms ideal bad t cε) :
    pmDist (physFold perms t (ideal 0)) (ideal t) ≤ Real.sqrt (4 * ((t : ℝ) * cε)) :=
  hybrid_pmDist_le_of_ideal_mass perms ideal bad t ((t : ℝ) * cε) hstep hnorm_ideal
    (bornWeightOn_accBad_le_of_noCompounding perms ideal bad t cε hnc)

/-! ## §6. Reducing `NoCompoundingWraps` to its irreducible frame-preservation core.

  `NoCompoundingWraps` (per-pass wrap mass `≤ cε` in the FINAL frame) splits into TWO parts:
    • the per-pass IDEAL deviation in the NATURAL frame `bornWeightOn (ideal (k+1)) (bad k) ≤ cε` — the
      PROVABLE half (concretely, the exponent-superposition lift of `idealDataBandTwoAtMul_…mass_le_R`), and
    • `FoldFramePreserved` — that this mass does NOT GROW when transported to the final frame `t`.
  The second is the IRREDUCIBLE core: it is exactly gidney2019 Thm 2.13's frame-preservation, the ONLY part
  GE2021 delegates.  Splitting here discharges the provable half and leaves only the frame-preservation
  carried, so `FoldTightAgreeOff` is closed modulo `FoldFramePreserved` alone (given the per-pass deviation). -/

/-- **`FoldFramePreserved`** — the ideal wrap mass does NOT grow when transported from the pass-`k` natural
    frame to the final frame `t`.  This is precisely gidney2019 Thm 2.13's frame-preservation assumption
    (the encoding frame survives the intervening passes).  Named obligation, NO free instance. -/
def FoldFramePreserved (perms : Nat → Equiv.Perm (Fin dim)) (ideal : Nat → QState dim)
    (bad : Nat → Finset (Fin dim)) (t : Nat) : Prop :=
  ∀ k, k < t → bornWeightOn (ideal t) (relocTo perms bad k t) ≤ bornWeightOn (ideal (k + 1)) (bad k)

/-- **★ `NoCompoundingWraps` = `FoldFramePreserved` + the per-pass IDEAL deviation.**  Splits the carried
    obligation, discharging the provable per-pass half and leaving only the frame-preservation core. -/
theorem noCompoundingWraps_of_framePreserved (perms : Nat → Equiv.Perm (Fin dim))
    (ideal : Nat → QState dim) (bad : Nat → Finset (Fin dim)) (t : Nat) (cε : ℝ)
    (hframe : FoldFramePreserved perms ideal bad t)
    (hpp : ∀ k, k < t → bornWeightOn (ideal (k + 1)) (bad k) ≤ cε) :
    NoCompoundingWraps perms ideal bad t cε :=
  fun k hk => le_trans (hframe k hk) (hpp k hk)

/-- **★★★ FoldTightAgreeOff — the tight bound modulo the IRREDUCIBLE `FoldFramePreserved` alone.**  The
    per-pass IDEAL deviation `hpp` is in-repo-provable (the exp-superposition lift of
    `idealDataBandTwoAtMul_…mass_le_R`); the AGREE-OFF, norm-collapse, and subadditive composition are
    PROVEN; the ONLY carried obligation is `FoldFramePreserved` (gidney2019 Thm 2.13).  Conclusion is the
    TIGHT `2·√(t·cε)` form. -/
theorem foldTight_pmDist_le_of_framePreserved (perms : Nat → Equiv.Perm (Fin dim))
    (ideal : Nat → QState dim) (bad : Nat → Finset (Fin dim)) (t : Nat) (cε : ℝ)
    (hstep : ∀ k, k < t → ∀ i, i ∉ bad k → permState (perms k) (ideal k) i 0 = ideal (k + 1) i 0)
    (hnorm_ideal : bornWeightOn (ideal 0) Finset.univ = bornWeightOn (ideal t) Finset.univ)
    (hframe : FoldFramePreserved perms ideal bad t)
    (hpp : ∀ k, k < t → bornWeightOn (ideal (k + 1)) (bad k) ≤ cε) :
    pmDist (physFold perms t (ideal 0)) (ideal t) ≤ Real.sqrt (4 * ((t : ℝ) * cε)) :=
  foldTight_pmDist_le_of_noCompounding perms ideal bad t cε hstep hnorm_ideal
    (noCompoundingWraps_of_framePreserved perms ideal bad t cε hframe hpp)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.not_mem_image_symm
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.hybrid_agree_off
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.hybrid_pmDist_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.bornWeightOn_eq_of_agree_off_of_univ_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.bornWeightOn_permState_univ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.physFold_bornWeightOn_univ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.hybrid_pmDist_le_of_ideal_mass
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.bornWeightOn_accBad_succ_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.accBad_eq_biUnion_relocTo
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.bornWeightOn_accBad_le_of_noCompounding
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.foldTight_pmDist_le_of_noCompounding
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.noCompoundingWraps_of_framePreserved
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff.foldTight_pmDist_le_of_framePreserved

end FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff
