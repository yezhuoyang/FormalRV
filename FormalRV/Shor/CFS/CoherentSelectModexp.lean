/-
  FormalRV.Shor.CFS.CoherentSelectModexp — the FIRST `|e⟩`-register coherent modexp oracle on the
  REAL welded Gidney circuit (the same-object target of `COHERENT_ORACLE_TARGET.md`).

  `selectModexp` = `selectGate` over the exponent register `[gidney25Dim, gidney25Dim+m)`, one guarded
  branch per exponent value `e`, whose body is the exact full-width fixed-`e` Gidney modexp
  `gidney25ApproxModexp`.  On a basis input whose exponent register decodes to `e₀ < 2^m`, the
  multiplexer collapses (via `selectGate_applyNat_eq_branch`) to exactly the `e₀` branch, whose output
  register decodes mod `N` to `g^{e₀} mod N` (via `fixedExpFullWidthExact_correct`).  ONE syntactic
  circuit `C = selectModexp …` appears in BOTH a semantic clause (`selectModexp_value`,
  `selectModexp_uc_eval`) and a resource clause (`selectModexp_tcount`), counted on the identical `C`.

  HONEST cost: `selectModexp` is EXPONENTIAL in `m` (one welded branch per exponent value, each
  `m`-fold controlled — see `guardTcount`).  It is a brute-force coherent enumeration, NOT the
  efficient Gidney oracle, and is NOT connected to QPE / masked period-finding success — see
  `COHERENT_ORACLE_TARGET.md`.
-/
import FormalRV.Shor.CFS.CoherentSelect
import FormalRV.Shor.CFS.CoherentModexp

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open scoped BigOperators

/-- The fixed-`e` welded modexp branch payload (exact full-width CRT reconstruction). -/
noncomputable def selectModexpBody (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits : Nat) : Nat → Gate :=
  fun e => gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
    (∏ i : Fin numP, P i.val) (crtSteps P numP bits)

/-- The `|e⟩`-register coherent-select modexp oracle: exponent register above the Gidney circuit at
    `[gidney25Dim, gidney25Dim+m)`, guard scratch at `[gidney25Dim+m, gidney25Dim+2m)`. -/
noncomputable def selectModexp (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits : Nat) : Gate :=
  selectGate (gidney25Dim accBits w bits numWin numP) (gidney25Dim accBits w bits numWin numP + m) m
    (selectModexpBody P ainvss numP w bits numWin g N m accBits)

/-- Total dimension: Gidney register + exponent register + guard scratch. -/
def selectModexpDim (accBits w bits numWin numP m : Nat) : Nat :=
  gidney25Dim accBits w bits numWin numP + 2 * m

theorem crtSteps_bounded (P : Nat → Nat) (numP bits : Nat) :
    ∀ t ∈ crtSteps P numP bits, t.1 < numP ∧ t.2.1 < bits := by
  intro t ht
  unfold crtSteps at ht
  rw [List.mem_flatMap] at ht
  obtain ⟨j, hj, ht⟩ := ht
  rw [List.mem_map] at ht
  obtain ⟨k, hk, rfl⟩ := ht
  rw [List.mem_range] at hj hk
  exact ⟨hj, hk⟩

/-- Every branch body is well-typed at the Gidney dimension. -/
theorem selectModexpBody_wellTyped (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) :
    ∀ e, Gate.WellTyped (gidney25Dim accBits w bits numWin numP)
      (selectModexpBody P ainvss numP w bits numWin g N m accBits e) := fun e =>
  gidney25ApproxModexp_wellTyped P ainvss numP w bits numWin g N e m accBits
    (∏ i : Fin numP, P i.val) (crtSteps P numP bits) hnumP hw hbits haccBits
    (crtSteps_bounded P numP bits)

/-- `0 < gidney25Dim` (the accumulator span alone is `3·accBits + 7 ≥ 7`). -/
theorem gidney25Dim_pos (accBits w bits numWin numP : Nat) :
    0 < gidney25Dim accBits w bits numWin numP := by
  have h7 : accSpan accBits = 3 * accBits + 7 := by simp only [accSpan, loBase, adder_n_qubits]; omega
  have hge : accSpan accBits ≤ gidney25Dim accBits w bits numWin numP := by
    simp only [gidney25Dim]; exact Nat.le_add_right _ _
  omega

/-- **★ COHERENT `|e⟩`-SELECT MODEXP (basis value) ★.**  On any basis input whose exponent register
    `[gidney25Dim, gidney25Dim+m)` decodes to `e₀ < 2^m` (Gidney register loaded, guard scratch
    clean), the ONE multiplexer `selectModexp` produces an output register that decodes mod `N` to
    exactly `g^{e₀} mod N` — the multiplexer collapses to the selected fixed-`e₀` welded branch. -/
theorem selectModexp_value (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hodd : ∀ i : Fin numP, Odd (P i.val)) (hN : 2 ≤ N) (hm : 1 ≤ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (hLfit : ∏ i : Fin numP, P i.val ≤ 2 ^ accBits)
    (f : Nat → Bool)
    (hagree : ∀ p, p < gidney25Dim accBits w bits numWin numP →
      f p = gidney25Input accBits w bits numWin 0 p)
    (hsc : ∀ k, k < m → f (gidney25Dim accBits w bits numWin numP + m + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m)
    (hdec : decodeExp (gidney25Dim accBits w bits numWin numP) m f = e₀)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e₀ k * ainvss j k % (P j) = 1) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectModexp P ainvss numP w bits numWin g N m accBits) f) % N
      = g ^ e₀ % N := by
  have hwt := selectModexpBody_wellTyped P ainvss numP w bits numWin g N m accBits
    hnumP hw hbits haccBits
  -- collapse the multiplexer to the e₀ branch (all other branches idle on this input)
  have hbranch : Gate.applyNat (selectModexp P ainvss numP w bits numWin g N m accBits) f
      = Gate.applyNat (selectModexpBody P ainvss numP w bits numWin g N m accBits e₀) f := by
    unfold selectModexp
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + m) m (selectModexpDim accBits w bits numWin numP m)
      (selectModexpBody P ainvss numP w bits numWin g N m accBits)
      (fun e => wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt e))
      (fun e k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt e))
      (fun e k => wellTyped_avoids _ _ (by omega) _ (hwt e))
      (le_refl _) (by simp only [selectModexpDim]; omega) f hsc e₀ he₀ hdec
  rw [hbranch]
  -- the body's output register depends only on the Gidney register (frame) → fixed-e₀ value
  have htarget : gidney_target_val (accBits + 1)
        (Gate.applyNat (selectModexpBody P ainvss numP w bits numWin g N m accBits e₀) f)
      = gidney_target_val (accBits + 1)
        (Gate.applyNat (selectModexpBody P ainvss numP w bits numWin g N m accBits e₀)
          (gidney25Input accBits w bits numWin 0)) := by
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
  rw [htarget]
  exact fixedExpFullWidthExact_correct P ainvss numP w bits numWin g N e₀ m accBits
    hw hbits haccBits hP hodd hN hm he₀ hco hL hLfit

/-- **`selectModexp` is well-typed** at `selectModexpDim` (every guarded branch fits). -/
theorem selectModexp_wellTyped (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) :
    Gate.WellTyped (selectModexpDim accBits w bits numWin numP m)
      (selectModexp P ainvss numP w bits numWin g N m accBits) := by
  have hwt := selectModexpBody_wellTyped P ainvss numP w bits numWin g N m accBits
    hnumP hw hbits haccBits
  unfold selectModexp
  refine selectGate_wellTyped (gidney25Dim accBits w bits numWin numP)
    (gidney25Dim accBits w bits numWin numP + m) m (selectModexpDim accBits w bits numWin numP m)
    (selectModexpBody P ainvss numP w bits numWin g N m accBits)
    (by simp only [selectModexpDim]; have := gidney25Dim_pos accBits w bits numWin numP; omega)
    (fun e _ => ?_)
  exact guardOn_wellTyped (gidney25Dim accBits w bits numWin numP) e
    (gidney25Dim accBits w bits numWin numP + m) (selectModexpDim accBits w bits numWin numP m)
    (selectModexpBody P ainvss numP w bits numWin g N m accBits e)
    (wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt e))
    (fun k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt e))
    (fun k => wellTyped_avoids _ _ (by omega) _ (hwt e))
    m (le_refl _) (by simp only [selectModexpDim]; omega)

/-- **UNITARY (`uc_eval`) LIFT** on the identical circuit `C = selectModexp`: `uc_eval (toUCom C)`
    acts on every basis state exactly as `Gate.applyNat C`.  Combined with `selectModexp_value`, this
    is the genuine coherent (superposition) action of the one multiplexer. -/
theorem selectModexp_uc_eval (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (f : Nat → Bool) :
    uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP m)
          (selectModexp P ainvss numP w bits numWin g N m accBits))
        * f_to_vec (selectModexpDim accBits w bits numWin numP m) f
      = f_to_vec (selectModexpDim accBits w bits numWin numP m)
          (Gate.applyNat (selectModexp P ainvss numP w bits numWin g N m accBits) f) :=
  uc_eval_toUCom_acts_on_basis _ _
    (selectModexp_wellTyped P ainvss numP w bits numWin g N m accBits hnumP hw hbits haccBits) f

/-- **Exact (EXPONENTIAL-in-`m`) T-count of the identical circuit `C = selectModexp`**: the sum over
    the `2^m` exponent branches of each branch's `guardTcount` (itself exponential in `m`).  This is
    counted on the SAME `C` named in `selectModexp_value`/`_uc_eval` — the same-object weld. -/
theorem selectModexp_tcount (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits : Nat) :
    Gate.tcount (selectModexp P ainvss numP w bits numWin g N m accBits)
      = ((List.range (2 ^ m)).map (fun e =>
          guardTcount (gidney25Dim accBits w bits numWin numP) e
            (gidney25Dim accBits w bits numWin numP + m) m
            (selectModexpBody P ainvss numP w bits numWin g N m accBits e))).sum := by
  unfold selectModexp
  exact selectGate_tcount (gidney25Dim accBits w bits numWin numP)
    (gidney25Dim accBits w bits numWin numP + m) m
    (selectModexpBody P ainvss numP w bits numWin g N m accBits)

/-- **★★ SAME-OBJECT COHERENT-SELECT MODEXP WELD ★★.**  The ONE syntactic circuit
    `C = selectModexp …` satisfies all three clauses simultaneously, on the identical `C`:
    (I) the UNITARY lift (`uc_eval (toUCom C)` acts as `applyNat C` on every basis state),
    (II) the VALUE (on an input whose exponent register decodes to `e₀`, the output decodes mod `N`
    to `g^{e₀} mod N`), and (III) the exact (exponential-in-`m`) RESOURCE (T-count of `C`).  The doc's
    `COHERENT_ORACLE_TARGET.md` same-object target, packaged. -/
theorem cfs_coherentSelect_modexp_weld (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N m accBits : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hodd : ∀ i : Fin numP, Odd (P i.val)) (hN : 2 ≤ N) (hm : 1 ≤ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (hLfit : ∏ i : Fin numP, P i.val ≤ 2 ^ accBits)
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
            (selectModexp P ainvss numP w bits numWin g N m accBits))
          * f_to_vec (selectModexpDim accBits w bits numWin numP m) g'
        = f_to_vec (selectModexpDim accBits w bits numWin numP m)
            (Gate.applyNat (selectModexp P ainvss numP w bits numWin g N m accBits) g'))
    -- (II) VALUE on the same `C`
    ∧ gidney_target_val (accBits + 1)
          (Gate.applyNat (selectModexp P ainvss numP w bits numWin g N m accBits) f) % N = g ^ e₀ % N
    -- (III) exact RESOURCE on the same `C`
    ∧ Gate.tcount (selectModexp P ainvss numP w bits numWin g N m accBits)
        = ((List.range (2 ^ m)).map (fun e =>
            guardTcount (gidney25Dim accBits w bits numWin numP) e
              (gidney25Dim accBits w bits numWin numP + m) m
              (selectModexpBody P ainvss numP w bits numWin g N m accBits e))).sum :=
  ⟨fun g' => selectModexp_uc_eval P ainvss numP w bits numWin g N m accBits hnumP hw hbits haccBits g',
   selectModexp_value P ainvss numP w bits numWin g N m accBits hnumP hw hbits haccBits hodd hN hm
     hco hL hLfit f hagree hsc e₀ he₀ hdec hP,
   selectModexp_tcount P ainvss numP w bits numWin g N m accBits⟩

/-! ## The `|e⟩`-register coherent-select modexp oracle passes the VERIFIER gate (axiom-clean). -/

#verify_clean selectModexp_value
#verify_clean selectModexp_wellTyped
#verify_clean selectModexp_uc_eval
#verify_clean selectModexp_tcount
#verify_clean cfs_coherentSelect_modexp_weld

end FormalRV.CFS

#verify_clean FormalRV.CFS.crtSteps_bounded
#verify_clean FormalRV.CFS.selectModexpBody_wellTyped
#verify_clean FormalRV.CFS.gidney25Dim_pos
