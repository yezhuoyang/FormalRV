/-
  FormalRV.Shor.CFS.CoherentTruncSelectModexp — the coherent `|e⟩`-register SELECT oracle on the
  paper's TRUNCATED, `f`-bit, SEEDED Gidney modexp branch (the efficient-parameter direction).

  Where `selectModexp` (CoherentSelectModexp) multiplexes the EXACT full-width branch, this file
  multiplexes the paper's TRUNCATED branch body `gidney25ApproxModexp … (accBits = f) … (Q = N≫t) …
  (filtered truncSteps)` — one coherent circuit `selectTruncModexp` with a real superposed exponent
  register above the Gidney register.  On a basis input whose exponent register decodes to `e₀`:
    * `selectTruncModexp_readout_seeded` — the selected branch reads out the paper's SEEDED truncated
      masked dot product `maskedDotVal … acc0 (truncSteps …)` (transports
      `gidney25TruncModexp_readout_seeded`);
    * `selectTruncModexp_deviation` — the clean-seed output deviates from `g^{e₀} mod N` by
      `≤ A·Δ_N(L) + A·2^t` ON THE COHERENT GATE (transports
      `gidney25TruncModexp_gexpN_deviation_of_modulus_dev`, faithful eq:deviated-sum-2, `Δ_N(L)`
      explicit);
    * `selectTruncModexp_uc_eval` — the unitary lift on the identical `C`;
    * `selectTruncModexp_tcount` — the exact (exponential-in-`m`) resource on the identical `C`;
    * `cfs_coherentTruncSelect_modexp_weld` — packages all four on the identical `C`.

  HONEST SCOPE (unchanged): `selectTruncModexp` is still the `2^m`-branch brute-force SELECT — resource
  EXPONENTIAL in `m`, NOT the paper's efficient coherent oracle.  The per-branch bodies now carry the
  paper's `f`-bit truncated deviation, but this is a VALUE/deviation oracle, NOT `ModMulImpl`, and is
  NOT yet connected to masked-QPE success.  The mod-`L` wraparound `Δ_N(L)` is EXPLICIT and carried
  (Assumption 1 bounds it, never asserted here).  The masked-state bridge is a separate step.
-/
import FormalRV.Shor.CFS.CoherentSelectModexp
import FormalRV.Shor.CFS.Gidney25DeviationBridge

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open scoped BigOperators

/-- The paper's TRUNCATED, `f`-bit fixed-`e` branch body: `gidney25ApproxModexp` with `accBits = f`,
    modulus `Q = N≫t`, and the FILTERED truncated step list (zero constants dropped). -/
noncomputable def selectTruncModexpBody (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) : Nat → Gate :=
  fun e => gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
    (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0))

/-- The coherent-select TRUNCATED modexp oracle: exponent register `[gidney25Dim, gidney25Dim+m)`,
    guard scratch `[gidney25Dim+m, gidney25Dim+2m)`, `2^m` guarded truncated branches. -/
noncomputable def selectTruncModexp (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) : Gate :=
  selectGate (gidney25Dim accBits w bits numWin numP) (gidney25Dim accBits w bits numWin numP + m) m
    (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t)

/-- Every truncated branch body is well-typed at the Gidney dimension (indices from
    `truncSteps_filter_valid`). -/
theorem selectTruncModexpBody_wellTyped (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQpos : 0 < N / 2 ^ t) :
    ∀ e, Gate.WellTyped (gidney25Dim accBits w bits numWin numP)
      (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t e) := fun e =>
  gidney25ApproxModexp_wellTyped P ainvss numP w bits numWin g N e m accBits
    (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0))
    hnumP hw hbits haccBits
    (fun s hs => ⟨(truncSteps_filter_valid P numP N bits t hQpos s hs).1,
                  (truncSteps_filter_valid P numP N bits t hQpos s hs).2.1⟩)

/-- **Collapse + frame:** on an input whose exponent register decodes to `e₀` (Gidney register loaded
    to seed `acc0`, scratch clean), the multiplexer's output register equals the selected truncated
    branch's output register on the clean seeded Gidney input.  The shared boilerplate of the readout
    and deviation theorems. -/
theorem selectTruncModexp_target_eq (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (acc0 : Nat) (f : Nat → Bool)
    (hagree : ∀ p, p < gidney25Dim accBits w bits numWin numP →
      f p = gidney25Input accBits w bits numWin acc0 p)
    (hsc : ∀ k, k < m → f (gidney25Dim accBits w bits numWin numP + m + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hdec : decodeExp (gidney25Dim accBits w bits numWin numP) m f = e₀) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t) f)
      = gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t e₀)
          (gidney25Input accBits w bits numWin acc0)) := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwt := selectTruncModexpBody_wellTyped P ainvss numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits hQpos
  have hbranch : Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t) f
      = Gate.applyNat (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t e₀) f := by
    unfold selectTruncModexp
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + m) m (selectModexpDim accBits w bits numWin numP m)
      (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t)
      (fun e => wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt e))
      (fun e k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt e))
      (fun e k => wellTyped_avoids _ _ (by omega) _ (hwt e))
      (le_refl _) (by simp only [selectModexpDim]; omega) f hsc e₀ he₀ hdec
  rw [hbranch]
  refine gidney_target_val_congr (accBits + 1) _ _ (fun i hi => ?_)
  have hti : target_idx i < gidney25Dim accBits w bits numWin numP := by
    have hsp : accSpan accBits = 3 * accBits + 7 := by
      simp only [accSpan, loBase, adder_n_qubits]; omega
    have hge : accSpan accBits ≤ gidney25Dim accBits w bits numWin numP := by
      simp only [gidney25Dim]; exact Nat.le_add_right _ _
    have ht : target_idx i = 3 * i + 1 := rfl
    omega
  exact applyNat_congr_lt (gidney25Dim accBits w bits numWin numP) _ (hwt e₀) _ _ hagree
    (target_idx i) hti

/-- **★ COHERENT TRUNCATED SELECT READ-OUT, SEEDED ★.**  On any basis input whose exponent register
    decodes to `e₀ < 2^m` (Gidney register at seed `acc0 < N≫t`, guard scratch clean), the coherent
    multiplexer reads out the paper's SEEDED truncated masked dot product for exponent `e₀`. -/
theorem selectTruncModexp_readout_seeded (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (acc0 : Nat) (hacc0 : acc0 < N / 2 ^ t)
    (f : Nat → Bool)
    (hagree : ∀ p, p < gidney25Dim accBits w bits numWin numP →
      f p = gidney25Input accBits w bits numWin acc0 p)
    (hsc : ∀ k, k < m → f (gidney25Dim accBits w bits numWin numP + m + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hdec : decodeExp (gidney25Dim accBits w bits numWin numP) m f = e₀)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e₀ k * ainvss j k % (P j) = 1) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t) f)
      = maskedDotVal (fun j k => (modexpProd g N m e₀ % P j).testBit k) (N / 2 ^ t) acc0
          (truncSteps P numP N bits t) := by
  rw [selectTruncModexp_target_eq P ainvss numP w bits numWin g N m accBits t hnumP hw hbits haccBits
        h2t acc0 f hagree hsc e₀ he₀ hdec]
  exact gidney25TruncModexp_readout_seeded P ainvss numP w bits numWin g N e₀ m accBits t acc0
    hw hbits haccBits h2t hQfit hacc0 hP

/-- **★★ COHERENT TRUNCATED SELECT DEVIATION FROM `g^{e₀} mod N` ★★.**  On a CLEAN-seed input whose
    exponent register decodes to `e₀ < 2^m`, the coherent multiplexer's output register (rescaled by
    `2^t`) deviates from `g^{e₀} mod N` by `≤ A·Δ_N(L) + A·2^t` (`A = numP·bits`, `Δ_N(L) = modDev N
    (∏P) 0`) — the paper's eq:deviated-sum-2 numerator, ON THE COHERENT GATE, `Δ_N(L)` explicit. -/
theorem selectTruncModexp_deviation (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (f : Nat → Bool)
    (hagree : ∀ p, p < gidney25Dim accBits w bits numWin numP →
      f p = gidney25Input accBits w bits numWin 0 p)
    (hsc : ∀ k, k < m → f (gidney25Dim accBits w bits numWin numP + m + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hdec : decodeExp (gidney25Dim accBits w bits numWin numP) m f = e₀)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e₀ k * ainvss j k % (P j) = 1) :
    modDev N (g ^ e₀ % N)
        (gidney_target_val (accBits + 1)
            (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t) f) * 2 ^ t)
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t := by
  rw [selectTruncModexp_target_eq P ainvss numP w bits numWin g N m accBits t hnumP hw hbits haccBits
        h2t 0 f hagree hsc e₀ he₀ hdec]
  exact gidney25TruncModexp_gexpN_deviation_of_modulus_dev P ainvss numP w bits numWin g N e₀ m accBits
    t hw hbits haccBits h2t hQfit hNge hm he₀ hco hL hP

/-- **`selectTruncModexp` is well-typed** at `selectModexpDim` (every guarded truncated branch fits). -/
theorem selectTruncModexp_wellTyped (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) :
    Gate.WellTyped (selectModexpDim accBits w bits numWin numP m)
      (selectTruncModexp P ainvss numP w bits numWin g N m accBits t) := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwt := selectTruncModexpBody_wellTyped P ainvss numP w bits numWin g N m accBits t
    hnumP hw hbits haccBits hQpos
  unfold selectTruncModexp
  refine selectGate_wellTyped (gidney25Dim accBits w bits numWin numP)
    (gidney25Dim accBits w bits numWin numP + m) m (selectModexpDim accBits w bits numWin numP m)
    (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t)
    (by simp only [selectModexpDim]; have := gidney25Dim_pos accBits w bits numWin numP; omega)
    (fun e _ => ?_)
  exact guardOn_wellTyped (gidney25Dim accBits w bits numWin numP) e
    (gidney25Dim accBits w bits numWin numP + m) (selectModexpDim accBits w bits numWin numP m)
    (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t e)
    (wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt e))
    (fun k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt e))
    (fun k => wellTyped_avoids _ _ (by omega) _ (hwt e))
    m (le_refl _) (by simp only [selectModexpDim]; omega)

/-- **UNITARY (`uc_eval`) LIFT** on the identical coherent gate `C = selectTruncModexp`. -/
theorem selectTruncModexp_uc_eval (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (f : Nat → Bool) :
    uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectTruncModexp P ainvss numP w bits numWin g N m accBits t))
        * f_to_vec (selectModexpDim accBits w bits numWin numP m) f
      = f_to_vec (selectModexpDim accBits w bits numWin numP m)
          (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t) f) :=
  uc_eval_toUCom_acts_on_basis _ _
    (selectTruncModexp_wellTyped P ainvss numP w bits numWin g N m accBits t
      hnumP hw hbits haccBits h2t) f

/-- **Exact (EXPONENTIAL-in-`m`) T-count** of the identical coherent gate `C = selectTruncModexp`. -/
theorem selectTruncModexp_tcount (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat) :
    Gate.tcount (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
      = ((List.range (2 ^ m)).map (fun e =>
          guardTcount (gidney25Dim accBits w bits numWin numP) e
            (gidney25Dim accBits w bits numWin numP + m) m
            (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t e))).sum := by
  unfold selectTruncModexp
  exact selectGate_tcount (gidney25Dim accBits w bits numWin numP)
    (gidney25Dim accBits w bits numWin numP + m) m
    (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t)

/-- **★★ SAME-OBJECT COHERENT TRUNCATED SELECT WELD ★★.**  The ONE syntactic circuit
    `C = selectTruncModexp …` simultaneously: (I) is a UNITARY acting as `applyNat C` on every basis
    state, (II) DEVIATES from `g^{e₀} mod N` by `≤ A·Δ_N(L) + A·2^t` on the clean-seed input decoding
    to `e₀` (faithful eq:deviated-sum-2), and (III) has the exact (exponential-in-`m`) RESOURCE
    T-count — all on the identical `C`. -/
theorem cfs_coherentTruncSelect_modexp_weld (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (f : Nat → Bool)
    (hagree : ∀ p, p < gidney25Dim accBits w bits numWin numP →
      f p = gidney25Input accBits w bits numWin 0 p)
    (hsc : ∀ k, k < m → f (gidney25Dim accBits w bits numWin numP + m + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hdec : decodeExp (gidney25Dim accBits w bits numWin numP) m f = e₀)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e₀ k * ainvss j k % (P j) = 1) :
    -- (I) UNITARY on the identical `C`
    (∀ g' : Nat → Bool,
      uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
            (selectTruncModexp P ainvss numP w bits numWin g N m accBits t))
          * f_to_vec (selectModexpDim accBits w bits numWin numP m) g'
        = f_to_vec (selectModexpDim accBits w bits numWin numP m)
            (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t) g'))
    -- (II) DEVIATION on the same `C`
    ∧ modDev N (g ^ e₀ % N)
          (gidney_target_val (accBits + 1)
              (Gate.applyNat (selectTruncModexp P ainvss numP w bits numWin g N m accBits t) f)
            * 2 ^ t)
        ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t
    -- (III) exact RESOURCE on the same `C`
    ∧ Gate.tcount (selectTruncModexp P ainvss numP w bits numWin g N m accBits t)
        = ((List.range (2 ^ m)).map (fun e =>
            guardTcount (gidney25Dim accBits w bits numWin numP) e
              (gidney25Dim accBits w bits numWin numP + m) m
              (selectTruncModexpBody P ainvss numP w bits numWin g N m accBits t e))).sum :=
  ⟨fun g' => selectTruncModexp_uc_eval P ainvss numP w bits numWin g N m accBits t
      hnumP hw hbits haccBits h2t g',
   selectTruncModexp_deviation P ainvss numP w bits numWin g N m accBits t hnumP hw hbits haccBits h2t
     hQfit hNge hm hco hL f hagree hsc e₀ he₀ hdec hP,
   selectTruncModexp_tcount P ainvss numP w bits numWin g N m accBits t⟩

/-! ## The coherent TRUNCATED `|e⟩`-select modexp oracle passes the VERIFIER gate (axiom-clean). -/

#verify_clean selectTruncModexp_readout_seeded
#verify_clean selectTruncModexp_deviation
#verify_clean selectTruncModexp_wellTyped
#verify_clean selectTruncModexp_uc_eval
#verify_clean selectTruncModexp_tcount
#verify_clean cfs_coherentTruncSelect_modexp_weld

end FormalRV.CFS

#verify_clean FormalRV.CFS.selectTruncModexpBody_wellTyped
#verify_clean FormalRV.CFS.selectTruncModexp_target_eq
