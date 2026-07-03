/-
  FormalRV.Shor — SelectedCosetAccumulatorBridge: the accumulator-level coset off-bad bridge + the
  honest BLOCKING theorem for the plain selected-coset gate.

  The kron-split pipeline (`SelectedCosetFootprintSuperposition`) isolates the physical accumulator
  superposition `∑_{y ∈ cosetWindow(1)} c_y · |vy y⟩` as a tensor factor of the actual post-oracle data
  state.  This file settles what that object can and cannot be welded to:

  ★ POSITIVE (the engine for the paper's lookup-add multiplier):  for the SHIFT map `vy y = y + S` — the
    accumulator map the coset deviation infrastructure actually models (`CosetFoldWindowed`: numAdds
    lookup-additions of mod-N-reduced table constants move EVERY window representative in lockstep by the
    accumulated sum `S`, with `S < numAdds·N`) — the accumulator superposition IS `cosetState (1+S)`
    EXACTLY (`accMapState_shift_eq_cosetState`), and hence agrees with the ideal REDUCED
    `cosetState ((1+S) % N)` off an explicit bad set with Born mass ≤ numAdds/2^cm on BOTH sides
    (`accMapState_shift_offBad_cosetState`, via `cosetState_multiWrap_agree_off`).  `(1+S) % N` is the
    residue slot where `ehModexpGroupTarget` plugs in once a gate with lookup-add semantics is welded
    (cf. `idealAcc_modEq_runningSum`).

  ★ NEGATIVE (a separated-dilation GUARDRAIL for the pre-QFT `DataRelabelAgreeOff` on the CURRENT gate):
    the actual PROVEN semantics of `twoBaseWindowedExpGateAsym` under its no-wrap hypotheses is the DILATION
    `vy y = (y_inv^e₂·g^e₁)·y` (`finalY_eq_dilation` — exactly the `finalY` of
    `postOracle_controlFront_factorization`).  Dilated windows `{K·(1+jN)}` are value-SEPARATED for
    separated `K`, so two control branches whose dilation constants satisfy the separation hypothesis
    `K·(1+(2^cm−1)N) < K'` (the larger fitting the register) can NEVER both be data-permutation-related to
    a COMMON ideal data state off a shared small bad set: the bad set must swallow one branch's ENTIRE
    accumulator mass (`dilated_sameIdeal_forces_full_badMass`).  Since `DataRelabelAgreeOff` demands ONE
    σ/badY for ALL control outcomes and the EH fibre regrouping demands a common ideal data state per group
    target, this GUARDRAIL blocks the naive dilation-based bridge plan.  HONEST SCOPE: it is NOT a global
    impossibility theorem for the gate — no concrete same-target separated EH branch PAIR (same
    `K ≡ K' (mod N)`, separation AND register fit simultaneously) is exhibited here.  The paper-faithful
    weld goes through the lookup-add (window-shift) oracle, whose accumulator engine is the positive half
    above.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.GidneyInPlace.OutOfPlaceCoset.Proof.CosetFold
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.SelectedCosetAccumulatorBridge

open scoped BigOperators
open FormalRV.Framework (basis_vector basis_vector_apply)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow cosetWindow_card)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState)
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Shor.GidneyInPlace.CosetFold (cosetState_multiWrap_agree_off cosetState_bornWeightOn_eq)

/-- **The mapped accumulator superposition**: the coset-window superposition of residue `r`, with each
    representative `y` sent to the accumulator value `vy y` (uniform coset amplitude `1/√2^cm`).  This is
    the accumulator tensor factor the kron-split pipeline isolates
    (`SelectedCosetFootprintSuperposition.physDataFactor_ySum_sigmaData_weld` with `cf = 1/√2^cm`). -/
noncomputable def accMapState (bits N cm r : Nat) (vy : ℕ → ℕ) :
    Matrix (Fin (2 ^ bits)) (Fin 1) ℂ :=
  ∑ y ∈ cosetWindow (2 ^ bits) N cm r,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • basis_vector (2 ^ bits) (vy (y : Nat))

/-! ### ★ POSITIVE — the SHIFT map gives the coset state exactly, then off-bad the reduced target -/

/-- **The shifted accumulator superposition IS the coset state of the shifted residue** — an EXACT state
    equality, with no window-fit hypothesis (representatives pushed past `2^bits` drop out of BOTH sides).
    This is the state-level identification of the lookup-add accumulator map `y ↦ y + S`. -/
theorem accMapState_shift_eq_cosetState (bits N cm S : Nat) (hN : 0 < N) :
    accMapState bits N cm 1 (fun y => y + S) = cosetState (2 ^ bits) N cm (1 + S) := by
  funext i z
  have hz : z = 0 := Subsingleton.elim _ _
  subst hz
  unfold accMapState cosetState
  simp only [Matrix.sum_apply, Matrix.smul_apply, basis_vector_apply, smul_eq_mul]
  by_cases hi : i ∈ cosetWindow (2 ^ bits) N cm (1 + S)
  · obtain ⟨j, hj, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm (1 + S) hN i).mp hi
    rw [if_pos hi]
    have hy0lt : 1 + j * N < 2 ^ bits := by
      have := i.isLt
      omega
    rw [Finset.sum_eq_single (⟨1 + j * N, hy0lt⟩ : Fin (2 ^ bits))]
    · rw [if_pos (show (i : Nat) = ((⟨1 + j * N, hy0lt⟩ : Fin (2 ^ bits)) : Nat) + S by
          show (i : Nat) = 1 + j * N + S
          omega), mul_one]
    · intro y hyW hyne
      obtain ⟨j', hj', hyval⟩ := (mem_cosetWindow (2 ^ bits) N cm 1 hN y).mp hyW
      have hne : ¬ (i : Nat) = (y : Nat) + S := by
        intro habs
        have hjj : j' * N = j * N := by omega
        have hj'j : j' = j := Nat.eq_of_mul_eq_mul_right hN hjj
        exact hyne (Fin.ext (show (y : Nat) = 1 + j * N by omega))
      rw [if_neg hne, mul_zero]
    · intro habs
      exact absurd ((mem_cosetWindow (2 ^ bits) N cm 1 hN _).mpr ⟨j, hj, rfl⟩) habs
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro y hyW
    obtain ⟨j', hj', hyval⟩ := (mem_cosetWindow (2 ^ bits) N cm 1 hN y).mp hyW
    have hne : ¬ (i : Nat) = (y : Nat) + S := by
      intro habs
      exact hi ((mem_cosetWindow (2 ^ bits) N cm (1 + S) hN i).mpr ⟨j', hj', by omega⟩)
    rw [if_neg hne, mul_zero]

/-- **★★ The accumulator off-bad coset bridge (positive engine).**  For the shift map `y ↦ y + S` with
    `S < numAdds·N` (the lookup-add accumulated sum: `numAdds` additions of mod-N-reduced constants), the
    physical accumulator superposition agrees with the ideal REDUCED `cosetState ((1+S) % N)` off an
    explicit bad set `B`, with Born mass ≤ `numAdds/2^cm` on BOTH sides.  `(1+S) % N` is the group-target
    slot (`ehModexpGroupTarget` once the lookup-add gate weld lands; cf. `idealAcc_modEq_runningSum`).
    Reuses `cosetState_multiWrap_agree_off` — coset-vs-coset deviation, NOT a selected representative,
    NOT a basis-vector shortcut. -/
theorem accMapState_shift_offBad_cosetState (bits N cm S numAdds : Nat)
    (hN : 0 < N) (hS : S < numAdds * N) :
    ∃ B : Finset (Fin (2 ^ bits)),
      (∀ i, i ∉ B →
        accMapState bits N cm 1 (fun y => y + S) i 0
          = cosetState (2 ^ bits) N cm ((1 + S) % N) i 0)
      ∧ bornWeightOn (accMapState bits N cm 1 (fun y => y + S)) B ≤ (numAdds : ℝ) / 2 ^ cm
      ∧ bornWeightOn (cosetState (2 ^ bits) N cm ((1 + S) % N)) B ≤ (numAdds : ℝ) / 2 ^ cm := by
  have hdecomp : (1 + S) % N + (1 + S) / N * N = 1 + S := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div (1 + S) N
  have hqle : (1 + S) / N ≤ numAdds := by
    have h1 : 1 + S ≤ numAdds * N := by omega
    calc (1 + S) / N ≤ numAdds * N / N := Nat.div_le_div_right h1
      _ = numAdds := Nat.mul_div_cancel numAdds hN
  obtain ⟨B, hag, hm1, hm2⟩ :=
    cosetState_multiWrap_agree_off (2 ^ bits) N cm ((1 + S) % N) ((1 + S) / N) hN
  have hqcast : (((1 + S) / N : ℕ) : ℝ) / 2 ^ cm ≤ (numAdds : ℝ) / 2 ^ cm := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqle) (by positivity)
  refine ⟨B, ?_, ?_, le_trans hm2 hqcast⟩
  · intro i hi
    rw [accMapState_shift_eq_cosetState bits N cm S hN]
    calc cosetState (2 ^ bits) N cm (1 + S) i 0
        = cosetState (2 ^ bits) N cm ((1 + S) % N + (1 + S) / N * N) i 0 := by rw [hdecomp]
      _ = cosetState (2 ^ bits) N cm ((1 + S) % N) i 0 := hag i hi
  · rw [accMapState_shift_eq_cosetState bits N cm S hN]
    calc bornWeightOn (cosetState (2 ^ bits) N cm (1 + S)) B
        = bornWeightOn (cosetState (2 ^ bits) N cm ((1 + S) % N + (1 + S) / N * N)) B := by
          rw [hdecomp]
      _ ≤ (numAdds : ℝ) / 2 ^ cm := le_trans hm1 hqcast

/-! ### ★ CONTROL-INDEPENDENT universal top-wrap bad set (Deliverable A)

  `accMapState_shift_offBad_cosetState` returns an EXISTENTIAL, S-specific bad set — fine for one branch,
  but `DataRelabelAgreeOff` after the exponent/QFT control separation needs ONE bad set shared across ALL
  shifts.  `accTopWrapBad` is that named universal set: the register values whose window index `v/N` lies
  in the BOTTOM band `[0, numAdds)` or the TOP band `[2^cm, 2^cm+numAdds)`.  For EVERY `S < numAdds·N` the
  shifted coset accumulator agrees with `cosetState ((1+S)%N)` off this SAME set, mass ≤ numAdds/2^cm. -/

/-- The universal top-wrap bad set: window index `v/N` in `[0, numAdds) ∪ [2^cm, 2^cm+numAdds)`. -/
def accTopWrapBad (bits N cm numAdds : Nat) : Finset (Fin (2 ^ bits)) :=
  Finset.univ.filter (fun v : Fin (2 ^ bits) =>
    (v : Nat) / N < numAdds ∨ (2 ^ cm ≤ (v : Nat) / N ∧ (v : Nat) / N < 2 ^ cm + numAdds))

/-- **Card bound.**  On any coset window whose base index `a/N ≤ numAdds`, the universal bad set meets
    the window in at most `numAdds` representatives — an injection `i ↦ (bottom-index | top-index)` into
    `range numAdds`: bottom reps `i/N ∈ [a/N, numAdds)` map to `i/N − a/N ∈ [0, numAdds − a/N)`; top reps
    `i/N ∈ [2^cm, a/N+2^cm)` map to `(i/N − 2^cm) + (numAdds − a/N) ∈ [numAdds − a/N, numAdds)`. -/
theorem card_accTopWrapBad_inter_window_le (bits N cm numAdds a : Nat) (hN : 0 < N)
    (hb : a / N ≤ numAdds) :
    ((accTopWrapBad bits N cm numAdds).filter (· ∈ cosetWindow (2 ^ bits) N cm a)).card ≤ numAdds := by
  classical
  -- each element carries a window index j; `p` is a GENUINELY OPAQUE stand-in for `a/N`
  -- (omega cannot subtract a division-by-variable atom, but it handles a free variable `p`)
  have hmem : ∀ i ∈ (accTopWrapBad bits N cm numAdds).filter (· ∈ cosetWindow (2 ^ bits) N cm a),
      ∃ p j, a / N = p ∧ j < 2 ^ cm ∧ (i : Nat) = a + j * N ∧ (i : Nat) / N = p + j
        ∧ (p + j < numAdds ∨ (2 ^ cm ≤ p + j ∧ p + j < 2 ^ cm + numAdds)) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hbad, hwin⟩ := hi
    rw [accTopWrapBad, Finset.mem_filter] at hbad
    obtain ⟨j, hj, hij⟩ := (mem_cosetWindow (2 ^ bits) N cm a hN i).mp hwin
    have hdiv : (i : Nat) / N = a / N + j := by rw [hij, Nat.add_mul_div_right a j hN]
    have hc := hbad.2
    rw [hdiv] at hc
    exact ⟨a / N, j, rfl, hj, hij, hdiv, hc⟩
  refine (Finset.card_le_card_of_injOn
      (s := (accTopWrapBad bits N cm numAdds).filter (· ∈ cosetWindow (2 ^ bits) N cm a))
      (t := Finset.range numAdds)
      (fun i => if (i : Nat) / N < numAdds then (i : Nat) / N - a / N
                else ((i : Nat) / N - 2 ^ cm) + (numAdds - a / N))
      (fun i hi => ?_) (fun i hi i' hi' heq => ?_)).trans_eq (Finset.card_range numAdds)
  · obtain ⟨p, j, hp, hj, hij, hdiv, hcond⟩ := hmem i hi
    have hbp : p ≤ numAdds := hp ▸ hb
    simp only [Finset.mem_coe, Finset.mem_range, hdiv, hp]
    by_cases hbr : p + j < numAdds
    · rw [if_pos hbr]; omega
    · rw [if_neg hbr]
      rcases hcond with h | h
      · exact absurd h hbr
      · omega
  · obtain ⟨p, j, hp, hj, hij, hdiv, hcond⟩ := hmem i hi
    obtain ⟨p', j', hp', hj', hij', hdiv', hcond'⟩ := hmem i' hi'
    have hbp : p ≤ numAdds := hp ▸ hb
    have hpp' : p' = p := hp' ▸ hp
    rw [hpp'] at hdiv' hcond'
    dsimp only at heq
    rw [hdiv, hdiv', hp] at heq
    have hjeq : j = j' := by
      by_cases hbr : p + j < numAdds <;> by_cases hbr' : p + j' < numAdds
      · rw [if_pos hbr, if_pos hbr'] at heq; omega
      · rw [if_pos hbr, if_neg hbr'] at heq
        rcases hcond' with h | h
        · exact absurd h hbr'
        · omega
      · rw [if_neg hbr, if_pos hbr'] at heq
        rcases hcond with h | h
        · exact absurd h hbr
        · omega
      · rw [if_neg hbr, if_neg hbr'] at heq; omega
    exact Fin.ext (by rw [hij, hij', hjeq])

/-- **Born mass on the universal bad set** (any base with `a/N ≤ numAdds`). -/
theorem cosetState_bornWeightOn_accTopWrapBad_le (bits N cm numAdds a : Nat) (hN : 0 < N)
    (hb : a / N ≤ numAdds) :
    bornWeightOn (cosetState (2 ^ bits) N cm a) (accTopWrapBad bits N cm numAdds)
      ≤ (numAdds : ℝ) / 2 ^ cm := by
  rw [cosetState_bornWeightOn_eq]
  have hcard := card_accTopWrapBad_inter_window_le bits N cm numAdds a hN hb
  have hcardR : (((accTopWrapBad bits N cm numAdds).filter
      (· ∈ cosetWindow (2 ^ bits) N cm a)).card : ℝ) ≤ (numAdds : ℝ) := by exact_mod_cast hcard
  gcongr

/-- **★★ Deliverable A — the CONTROL-INDEPENDENT off-bad coset bridge.**  For EVERY `S < numAdds·N`, the
    shifted coset accumulator `accMapState … (·+S)` agrees with the ideal `cosetState … ((1+S)%N)` off the
    SAME universal set `accTopWrapBad`, with Born mass ≤ numAdds/2^cm on BOTH sides.  Agreement is direct
    (off the top/bottom bands the shifted and reduced windows coincide, index-wise); masses via
    `card_accTopWrapBad_inter_window_le` (physical base `1+S`, index `(1+S)/N ≤ numAdds`; ideal base
    `(1+S)%N`, index `0`).  No existential branch-specific set. -/
theorem accMapState_shift_offBad_cosetState_univ (bits N cm S numAdds : Nat)
    (hN : 0 < N) (hS : S < numAdds * N) :
    (∀ i, i ∉ accTopWrapBad bits N cm numAdds →
        accMapState bits N cm 1 (fun y => y + S) i 0
          = cosetState (2 ^ bits) N cm ((1 + S) % N) i 0)
    ∧ bornWeightOn (accMapState bits N cm 1 (fun y => y + S)) (accTopWrapBad bits N cm numAdds)
        ≤ (numAdds : ℝ) / 2 ^ cm
    ∧ bornWeightOn (cosetState (2 ^ bits) N cm ((1 + S) % N)) (accTopWrapBad bits N cm numAdds)
        ≤ (numAdds : ℝ) / 2 ^ cm := by
  have hq : (1 + S) / N ≤ numAdds := by
    have h1 : 1 + S ≤ numAdds * N := by omega
    calc (1 + S) / N ≤ numAdds * N / N := Nat.div_le_div_right h1
      _ = numAdds := Nat.mul_div_cancel numAdds hN
  have hr : (1 + S) % N < N := Nat.mod_lt _ hN
  refine ⟨fun i hbad => ?_, ?_, ?_⟩
  · -- agreement off the universal bands
    rw [accMapState_shift_eq_cosetState bits N cm S hN]
    have hbad' : ¬ ((i : Nat) / N < numAdds
        ∨ (2 ^ cm ≤ (i : Nat) / N ∧ (i : Nat) / N < 2 ^ cm + numAdds)) := by
      intro h
      exact hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hd : (1 + S) % N + (1 + S) / N * N = 1 + S := by
      rw [Nat.mul_comm ((1 + S) / N) N]; exact Nat.mod_add_div (1 + S) N
    have hmemEq : i ∈ cosetWindow (2 ^ bits) N cm (1 + S)
        ↔ i ∈ cosetWindow (2 ^ bits) N cm ((1 + S) % N) := by
      constructor
      · intro hin
        obtain ⟨j, hj, hij⟩ := (mem_cosetWindow (2 ^ bits) N cm (1 + S) hN i).mp hin
        have hdiv : (i : Nat) / N = (1 + S) / N + j := by
          rw [hij, Nat.add_mul_div_right (1 + S) j hN]
        have hjlt : (1 + S) / N + j < 2 ^ cm := by omega
        refine (mem_cosetWindow (2 ^ bits) N cm ((1 + S) % N) hN i).mpr ⟨(1 + S) / N + j, hjlt, ?_⟩
        calc (i : Nat) = 1 + S + j * N := hij
          _ = ((1 + S) % N + (1 + S) / N * N) + j * N := by rw [hd]
          _ = (1 + S) % N + ((1 + S) / N + j) * N := by ring
      · intro hin
        obtain ⟨j, hj, hij⟩ := (mem_cosetWindow (2 ^ bits) N cm ((1 + S) % N) hN i).mp hin
        have hdiv : (i : Nat) / N = j := by
          rw [hij, Nat.add_mul_div_right ((1 + S) % N) j hN, Nat.div_eq_of_lt hr, Nat.zero_add]
        have hjge : (1 + S) / N ≤ j := by omega
        refine (mem_cosetWindow (2 ^ bits) N cm (1 + S) hN i).mpr
          ⟨j - (1 + S) / N, lt_of_le_of_lt (Nat.sub_le _ _) hj, ?_⟩
        have hsum : (1 + S) / N + (j - (1 + S) / N) = j := Nat.add_sub_cancel' hjge
        calc (i : Nat) = (1 + S) % N + j * N := hij
          _ = (1 + S) % N + ((1 + S) / N + (j - (1 + S) / N)) * N := by rw [hsum]
          _ = ((1 + S) % N + (1 + S) / N * N) + (j - (1 + S) / N) * N := by ring
          _ = 1 + S + (j - (1 + S) / N) * N := by rw [hd]
    show (if i ∈ cosetWindow (2 ^ bits) N cm (1 + S) then ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) else 0)
       = (if i ∈ cosetWindow (2 ^ bits) N cm ((1 + S) % N) then ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) else 0)
    by_cases hin : i ∈ cosetWindow (2 ^ bits) N cm (1 + S)
    · rw [if_pos hin, if_pos (hmemEq.mp hin)]
    · rw [if_neg hin, if_neg (fun h => hin (hmemEq.mpr h))]
  · rw [accMapState_shift_eq_cosetState bits N cm S hN]
    have hbase : (1 + S) / N ≤ numAdds := hq
    exact cosetState_bornWeightOn_accTopWrapBad_le bits N cm numAdds (1 + S) hN hbase
  · exact cosetState_bornWeightOn_accTopWrapBad_le bits N cm numAdds ((1 + S) % N) hN
      (by rw [Nat.div_eq_of_lt hr]; exact Nat.zero_le _)

/-! ### ★★ Deliverable C — the ARBITRARY-BASE generalization (`r` instead of `1`).

  The fold over exponent windows chains passes: pass `k+1` consumes the reduced residue output of pass `k`.
  So the one-pass off-bad bridge must start from an ARBITRARY base residue `r`, not only `1`.  The
  underlying coset machinery (`cosetState_multiWrap_agree_off`, `cosetState_bornWeightOn_accTopWrapBad_le`)
  is already base-generic; only the `accMapState` wrapper hardcoded `1`.  These two lemmas remove that. -/

/-- **The shifted accumulator superposition at ARBITRARY base `r`** — `accMapState … r (·+S) =
    cosetState … (r+S)` exactly (base-`r` generalization of `accMapState_shift_eq_cosetState`; overflow
    representatives drop from both sides). -/
theorem accMapState_shift_eq_cosetState_base (bits N cm r S : Nat) (hN : 0 < N) :
    accMapState bits N cm r (fun y => y + S) = cosetState (2 ^ bits) N cm (r + S) := by
  funext i z
  have hz : z = 0 := Subsingleton.elim _ _
  subst hz
  unfold accMapState cosetState
  simp only [Matrix.sum_apply, Matrix.smul_apply, basis_vector_apply, smul_eq_mul]
  by_cases hi : i ∈ cosetWindow (2 ^ bits) N cm (r + S)
  · obtain ⟨j, hj, hval⟩ := (mem_cosetWindow (2 ^ bits) N cm (r + S) hN i).mp hi
    rw [if_pos hi]
    have hy0lt : r + j * N < 2 ^ bits := by
      have := i.isLt
      omega
    rw [Finset.sum_eq_single (⟨r + j * N, hy0lt⟩ : Fin (2 ^ bits))]
    · rw [if_pos (show (i : Nat) = ((⟨r + j * N, hy0lt⟩ : Fin (2 ^ bits)) : Nat) + S by
          show (i : Nat) = r + j * N + S
          omega), mul_one]
    · intro w hyW hyne
      obtain ⟨j', hj', hyval⟩ := (mem_cosetWindow (2 ^ bits) N cm r hN w).mp hyW
      have hne : ¬ (i : Nat) = (w : Nat) + S := by
        intro habs
        have hjj : j' * N = j * N := by omega
        have hj'j : j' = j := Nat.eq_of_mul_eq_mul_right hN hjj
        exact hyne (Fin.ext (show (w : Nat) = r + j * N by omega))
      rw [if_neg hne, mul_zero]
    · intro habs
      exact absurd ((mem_cosetWindow (2 ^ bits) N cm r hN _).mpr ⟨j, hj, rfl⟩) habs
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro w hyW
    obtain ⟨j', hj', hyval⟩ := (mem_cosetWindow (2 ^ bits) N cm r hN w).mp hyW
    have hne : ¬ (i : Nat) = (w : Nat) + S := by
      intro habs
      exact hi ((mem_cosetWindow (2 ^ bits) N cm (r + S) hN i).mpr ⟨j', hj', by omega⟩)
    rw [if_neg hne, mul_zero]

/-- **★★ The ARBITRARY-BASE control-independent off-bad coset bridge.**  For any base residue `r < N` and
    shift `S < numAdds·N`, `accMapState … r (·+S)` agrees with `cosetState … ((r+S)%N)` off the universal
    `accTopWrapBad`, Born mass `≤ numAdds/2^cm` on BOTH sides.  Base-`r` generalization of
    `accMapState_shift_offBad_cosetState_univ`; `(r+S)/N ≤ numAdds` now needs `r < N` (the base-1 bound
    `1+S ≤ numAdds·N` fails for `r`, so we use `Nat.div_lt_iff_lt_mul`). -/
theorem accMapState_shift_offBad_cosetState_univ_base (bits N cm r S numAdds : Nat)
    (hN : 0 < N) (hr : r < N) (hS : S < numAdds * N) :
    (∀ i, i ∉ accTopWrapBad bits N cm numAdds →
        accMapState bits N cm r (fun y => y + S) i 0
          = cosetState (2 ^ bits) N cm ((r + S) % N) i 0)
    ∧ bornWeightOn (accMapState bits N cm r (fun y => y + S)) (accTopWrapBad bits N cm numAdds)
        ≤ (numAdds : ℝ) / 2 ^ cm
    ∧ bornWeightOn (cosetState (2 ^ bits) N cm ((r + S) % N)) (accTopWrapBad bits N cm numAdds)
        ≤ (numAdds : ℝ) / 2 ^ cm := by
  have hq : (r + S) / N ≤ numAdds := by
    have h1 : r + S < (numAdds + 1) * N := by rw [Nat.add_mul, one_mul]; omega
    have h2 : (r + S) / N < numAdds + 1 := (Nat.div_lt_iff_lt_mul hN).mpr h1
    omega
  have hrmod : (r + S) % N < N := Nat.mod_lt _ hN
  refine ⟨fun i hbad => ?_, ?_, ?_⟩
  · rw [accMapState_shift_eq_cosetState_base bits N cm r S hN]
    have hbad' : ¬ ((i : Nat) / N < numAdds
        ∨ (2 ^ cm ≤ (i : Nat) / N ∧ (i : Nat) / N < 2 ^ cm + numAdds)) := by
      intro h
      exact hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hd : (r + S) % N + (r + S) / N * N = r + S := by
      rw [Nat.mul_comm ((r + S) / N) N]; exact Nat.mod_add_div (r + S) N
    have hmemEq : i ∈ cosetWindow (2 ^ bits) N cm (r + S)
        ↔ i ∈ cosetWindow (2 ^ bits) N cm ((r + S) % N) := by
      constructor
      · intro hin
        obtain ⟨j, hj, hij⟩ := (mem_cosetWindow (2 ^ bits) N cm (r + S) hN i).mp hin
        have hdiv : (i : Nat) / N = (r + S) / N + j := by
          rw [hij, Nat.add_mul_div_right (r + S) j hN]
        have hjlt : (r + S) / N + j < 2 ^ cm := by omega
        refine (mem_cosetWindow (2 ^ bits) N cm ((r + S) % N) hN i).mpr ⟨(r + S) / N + j, hjlt, ?_⟩
        calc (i : Nat) = r + S + j * N := hij
          _ = ((r + S) % N + (r + S) / N * N) + j * N := by rw [hd]
          _ = (r + S) % N + ((r + S) / N + j) * N := by ring
      · intro hin
        obtain ⟨j, hj, hij⟩ := (mem_cosetWindow (2 ^ bits) N cm ((r + S) % N) hN i).mp hin
        have hdiv : (i : Nat) / N = j := by
          rw [hij, Nat.add_mul_div_right ((r + S) % N) j hN, Nat.div_eq_of_lt hrmod, Nat.zero_add]
        have hjge : (r + S) / N ≤ j := by omega
        refine (mem_cosetWindow (2 ^ bits) N cm (r + S) hN i).mpr
          ⟨j - (r + S) / N, lt_of_le_of_lt (Nat.sub_le _ _) hj, ?_⟩
        have hsum : (r + S) / N + (j - (r + S) / N) = j := Nat.add_sub_cancel' hjge
        calc (i : Nat) = (r + S) % N + j * N := hij
          _ = (r + S) % N + ((r + S) / N + (j - (r + S) / N)) * N := by rw [hsum]
          _ = ((r + S) % N + (r + S) / N * N) + (j - (r + S) / N) * N := by ring
          _ = r + S + (j - (r + S) / N) * N := by rw [hd]
    show (if i ∈ cosetWindow (2 ^ bits) N cm (r + S) then ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) else 0)
       = (if i ∈ cosetWindow (2 ^ bits) N cm ((r + S) % N) then ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ)
          else 0)
    by_cases hin : i ∈ cosetWindow (2 ^ bits) N cm (r + S)
    · rw [if_pos hin, if_pos (hmemEq.mp hin)]
    · rw [if_neg hin, if_neg (fun h => hin (hmemEq.mpr h))]
  · rw [accMapState_shift_eq_cosetState_base bits N cm r S hN]
    exact cosetState_bornWeightOn_accTopWrapBad_le bits N cm numAdds (r + S) hN hq
  · exact cosetState_bornWeightOn_accTopWrapBad_le bits N cm numAdds ((r + S) % N) hN
      (by rw [Nat.div_eq_of_lt hrmod]; exact Nat.zero_le _)

/-! ### ★ NEGATIVE — the actual proven gate's map is a DILATION, and dilation BLOCKS the common-ideal weld -/

/-- **The actual proven accumulator map is the dilation `y ↦ K·y`.**  Under exactly the no-wrap hypotheses
    that `postOracle_controlFront_factorization` carries, the accumulator value
    `finalY = y_inv^e₂·(g^e₁·y % 2^bits) % 2^bits` is the plain integer product `(y_inv^e₂·g^e₁)·y` —
    a value-dilating map, NOT a window shift. -/
theorem finalY_eq_dilation (bits g y_inv e1 e2 y : Nat)
    (h1 : g ^ e1 * y < 2 ^ bits) (h2 : y_inv ^ e2 * (g ^ e1 * y) < 2 ^ bits) :
    y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits = (y_inv ^ e2 * g ^ e1) * y := by
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, mul_assoc]

/-- Two states each σ-related to a COMMON ideal off the same bad set agree with EACH OTHER off it.  (The
    ideal data state must be common per group target for the EH fibre regrouping — this transitivity turns
    "common ideal" into a cross-branch constraint on the physical states.) -/
theorem offBad_common_ideal_agree {dim : Nat} (φ₁ φ₂ ψ : Matrix (Fin dim) (Fin 1) ℂ)
    (σ : Equiv.Perm (Fin dim)) (B : Finset (Fin dim))
    (h1 : ∀ i, i ∉ B → φ₁ i 0 = ψ (σ i) 0)
    (h2 : ∀ i, i ∉ B → φ₂ i 0 = ψ (σ i) 0) :
    ∀ i, i ∉ B → φ₁ i 0 = φ₂ i 0 :=
  fun i hi => (h1 i hi).trans (h2 i hi).symm

/-- The dilated accumulator superposition has amplitude EXACTLY `1/√2^cm` at every image point
    `K·(1+jN)` (`j < 2^cm`): the dilation is injective on the window, so each image index is hit once. -/
theorem accMapState_dilated_apply_image (bits N cm K : Nat) (hN : 0 < N) (hK : 0 < K)
    (_hfit : K * (1 + (2 ^ cm - 1) * N) < 2 ^ bits) (j : Nat) (hj : j < 2 ^ cm)
    (i : Fin (2 ^ bits)) (hi : (i : Nat) = K * (1 + j * N)) :
    accMapState bits N cm 1 (fun y => K * y) i 0 = ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) := by
  have hjN : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N)
  have hKy : K * (1 + j * N) ≤ K * (1 + (2 ^ cm - 1) * N) := Nat.mul_le_mul (le_refl K) (by omega)
  have hy0lt : 1 + j * N < 2 ^ bits := by
    have h1K : 1 + j * N ≤ K * (1 + j * N) := Nat.le_mul_of_pos_left _ hK
    omega
  unfold accMapState
  simp only [Matrix.sum_apply, Matrix.smul_apply, basis_vector_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨1 + j * N, hy0lt⟩ : Fin (2 ^ bits))]
  · rw [if_pos (show (i : Nat) = K * ((⟨1 + j * N, hy0lt⟩ : Fin (2 ^ bits)) : Nat) from hi),
        mul_one]
  · intro y hyW hyne
    obtain ⟨j', hj', hyval⟩ := (mem_cosetWindow (2 ^ bits) N cm 1 hN y).mp hyW
    have hne : ¬ (i : Nat) = K * (y : Nat) := by
      intro habs
      rw [hyval] at habs
      have hKeq : K * (1 + j' * N) = K * (1 + j * N) := by omega
      have hyy : 1 + j' * N = 1 + j * N := Nat.eq_of_mul_eq_mul_left hK hKeq
      exact hyne (Fin.ext (show (y : Nat) = 1 + j * N by omega))
    rw [if_neg hne, mul_zero]
  · intro habs
    exact absurd ((mem_cosetWindow (2 ^ bits) N cm 1 hN _).mpr ⟨j, hj, rfl⟩) habs

/-- The `K'`-dilated accumulator superposition is ZERO strictly below `K'` (every `K'`-image is
    `≥ K'·1 = K'`). -/
theorem accMapState_dilated_zero_below (bits N cm K' : Nat) (hN : 0 < N) (_hK' : 0 < K')
    (i : Fin (2 ^ bits)) (hi : (i : Nat) < K') :
    accMapState bits N cm 1 (fun y => K' * y) i 0 = 0 := by
  unfold accMapState
  simp only [Matrix.sum_apply, Matrix.smul_apply, basis_vector_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro y hyW
  obtain ⟨j, hj, hyval⟩ := (mem_cosetWindow (2 ^ bits) N cm 1 hN y).mp hyW
  have hge : K' ≤ K' * (y : Nat) := Nat.le_mul_of_pos_right K' (by omega)
  have hne : ¬ (i : Nat) = K' * (y : Nat) := by omega
  rw [if_neg hne, mul_zero]

/-- **★★ SEPARATED-DILATION GUARDRAIL — no common-ideal data relabel across separated dilation branches.**
    Two control branches whose accumulator maps are dilations by SEPARATED constants `K < K'`
    (`K·(1+(2^cm−1)N) < K'`, the larger fitting the register) can NEVER both be data-permutation-related
    to a COMMON ideal data state `ψ` under ONE fixed `σ` off ONE shared bad set `B` — unless `B` swallows
    the ENTIRE accumulator mass of the `K`-branch: `1 ≤ bornWeightOn (accMapState … (K·)) B`.

    Context: `DataRelabelAgreeOff` demands one `σ`/`badY` across ALL control outcomes, the EH fibre
    regrouping demands a common ideal data state per group target, and the actual proven gate realizes
    dilations `K = y_inv^e₂·g^e₁` (`finalY_eq_dilation`).  ⚠ HONEST SCOPE: this rules out the bridge ONLY
    for branch pairs satisfying the separation + fit hypotheses; no concrete same-target EH pair (equal
    residues mod `N` with separation and register fit holding simultaneously) is exhibited here, so this is
    a GUARDRAIL against the naive dilation-based plan, not a proven global impossibility for the gate.
    The paper-faithful weld goes through the lookup-add (window-shift) oracle
    (`accMapState_shift_offBad_cosetState`).  No selected-representative encoding anywhere. -/
theorem dilated_sameIdeal_forces_full_badMass (bits N cm K K' : Nat)
    (hN : 0 < N) (hK : 0 < K)
    (hsep : K * (1 + (2 ^ cm - 1) * N) < K')
    (hfit' : K' * (1 + (2 ^ cm - 1) * N) < 2 ^ bits)
    (ψ : Matrix (Fin (2 ^ bits)) (Fin 1) ℂ) (σ : Equiv.Perm (Fin (2 ^ bits)))
    (B : Finset (Fin (2 ^ bits)))
    (h1 : ∀ i, i ∉ B → accMapState bits N cm 1 (fun y => K * y) i 0 = ψ (σ i) 0)
    (h2 : ∀ i, i ∉ B → accMapState bits N cm 1 (fun y => K' * y) i 0 = ψ (σ i) 0) :
    1 ≤ bornWeightOn (accMapState bits N cm 1 (fun y => K * y)) B := by
  classical
  have hK'pos : 0 < K' := by
    have : 0 ≤ K * (1 + (2 ^ cm - 1) * N) := Nat.zero_le _
    omega
  have hwpos : 0 < 1 + (2 ^ cm - 1) * N := by omega
  have hfit : K * (1 + (2 ^ cm - 1) * N) < 2 ^ bits := by
    have hKK' : K' ≤ K' * (1 + (2 ^ cm - 1) * N) := Nat.le_mul_of_pos_right K' hwpos
    omega
  have hwfit : 1 + (2 ^ cm - 1) * N < 2 ^ bits := by
    have : 1 + (2 ^ cm - 1) * N ≤ K * (1 + (2 ^ cm - 1) * N) := Nat.le_mul_of_pos_left _ hK
    omega
  have hdimpos : 0 < 2 ^ bits := Nat.two_pow_pos bits
  have hagree := offBad_common_ideal_agree _ _ ψ σ B h1 h2
  -- every K-image point must lie in B: off B the K-branch (amplitude 1/√2^cm) would equal the
  -- K'-branch, which is 0 there (all K-images sit strictly below K')
  have himg : ∀ i : Fin (2 ^ bits), (∃ j, j < 2 ^ cm ∧ (i : Nat) = K * (1 + j * N)) → i ∈ B := by
    rintro i ⟨j, hj, hij⟩
    by_contra hnB
    have hv1 := accMapState_dilated_apply_image bits N cm K hN hK hfit j hj i hij
    have hlt : (i : Nat) < K' := by
      have hjN : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N)
      have hKy : K * (1 + j * N) ≤ K * (1 + (2 ^ cm - 1) * N) :=
        Nat.mul_le_mul (le_refl K) (by omega)
      omega
    have hv2 := accMapState_dilated_zero_below bits N cm K' hN hK'pos i hlt
    have hcontr := hagree i hnB
    rw [hv1, hv2] at hcontr
    exact Complex.ofReal_ne_zero.mpr (by positivity) hcontr
  -- the K-image carries total Born mass 1, and it lies inside B
  have hmul_lt : ∀ y : Fin (2 ^ bits), y ∈ cosetWindow (2 ^ bits) N cm 1 →
      K * (y : Nat) < 2 ^ bits := by
    intro y hyW
    obtain ⟨j, hj, hyval⟩ := (mem_cosetWindow (2 ^ bits) N cm 1 hN y).mp hyW
    have hjN : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N)
    have hKy : K * (y : Nat) ≤ K * (1 + (2 ^ cm - 1) * N) := Nat.mul_le_mul (le_refl K) (by omega)
    omega
  have hsub : (cosetWindow (2 ^ bits) N cm 1).image
      (fun y : Fin (2 ^ bits) =>
        (⟨K * (y : Nat) % 2 ^ bits, Nat.mod_lt _ hdimpos⟩ : Fin (2 ^ bits))) ⊆ B := by
    intro i hiI
    obtain ⟨y, hyW, hfy⟩ := Finset.mem_image.mp hiI
    obtain ⟨j, hj, hyval⟩ := (mem_cosetWindow (2 ^ bits) N cm 1 hN y).mp hyW
    refine himg i ⟨j, hj, ?_⟩
    rw [← hfy]
    show K * (y : Nat) % 2 ^ bits = K * (1 + j * N)
    rw [Nat.mod_eq_of_lt (hmul_lt y hyW), hyval]
  have hinj : ∀ y ∈ cosetWindow (2 ^ bits) N cm 1, ∀ y' ∈ cosetWindow (2 ^ bits) N cm 1,
      (⟨K * (y : Nat) % 2 ^ bits, Nat.mod_lt _ hdimpos⟩ : Fin (2 ^ bits))
        = ⟨K * (y' : Nat) % 2 ^ bits, Nat.mod_lt _ hdimpos⟩ → y = y' := by
    intro y hyW y' hyW' heq
    have hval : K * (y : Nat) % 2 ^ bits = K * (y' : Nat) % 2 ^ bits := congrArg Fin.val heq
    rw [Nat.mod_eq_of_lt (hmul_lt y hyW), Nat.mod_eq_of_lt (hmul_lt y' hyW')] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hK hval)
  have hcast : ((2 ^ cm : ℕ) : ℝ) = (2 : ℝ) ^ cm := by push_cast; ring
  have hsumimg : ∑ i ∈ (cosetWindow (2 ^ bits) N cm 1).image
      (fun y : Fin (2 ^ bits) =>
        (⟨K * (y : Nat) % 2 ^ bits, Nat.mod_lt _ hdimpos⟩ : Fin (2 ^ bits))),
      Complex.normSq (accMapState bits N cm 1 (fun y => K * y) i 0) = 1 := by
    rw [Finset.sum_image hinj,
        Finset.sum_congr rfl (fun y hyW => by
          obtain ⟨j, hj, hyval⟩ := (mem_cosetWindow (2 ^ bits) N cm 1 hN y).mp hyW
          rw [accMapState_dilated_apply_image bits N cm K hN hK hfit j hj _
                (by show K * (y : Nat) % 2 ^ bits = K * (1 + j * N)
                    rw [Nat.mod_eq_of_lt (hmul_lt y hyW), hyval]),
              Complex.normSq_ofReal, div_mul_div_comm, one_mul,
              Real.mul_self_sqrt (by positivity)]),
        Finset.sum_const, cosetWindow_card (2 ^ bits) N cm 1 hN (by omega),
        nsmul_eq_mul, hcast, mul_one_div, div_self (by positivity : ((2 : ℝ) ^ cm) ≠ 0)]
  calc (1 : ℝ)
      = ∑ i ∈ (cosetWindow (2 ^ bits) N cm 1).image
          (fun y : Fin (2 ^ bits) =>
            (⟨K * (y : Nat) % 2 ^ bits, Nat.mod_lt _ hdimpos⟩ : Fin (2 ^ bits))),
          Complex.normSq (accMapState bits N cm 1 (fun y => K * y) i 0) := hsumimg.symm
    _ ≤ ∑ i ∈ B, Complex.normSq (accMapState bits N cm 1 (fun y => K * y) i 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Complex.normSq_nonneg _)
    _ = bornWeightOn (accMapState bits N cm 1 (fun y => K * y)) B := rfl

#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.accMapState_shift_eq_cosetState
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.accMapState_shift_offBad_cosetState
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.card_accTopWrapBad_inter_window_le
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.cosetState_bornWeightOn_accTopWrapBad_le
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.accMapState_shift_offBad_cosetState_univ
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.accMapState_shift_eq_cosetState_base
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.accMapState_shift_offBad_cosetState_univ_base
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.finalY_eq_dilation
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.offBad_common_ideal_agree
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.accMapState_dilated_apply_image
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.accMapState_dilated_zero_below
#verify_clean FormalRV.Shor.SelectedCosetAccumulatorBridge.dilated_sameIdeal_forces_full_badMass

end FormalRV.Shor.SelectedCosetAccumulatorBridge
