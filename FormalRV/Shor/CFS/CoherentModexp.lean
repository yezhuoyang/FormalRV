/-
  FormalRV.Shor.CFS.CoherentModexp — the FIRST coherent-CONTROL step on the actual welded Shor modexp.

  Using the new `controlGate` primitive (`CoherentControl.lean`), we place a control qubit ABOVE the
  fixed-`e` circuit `gidney25ApproxModexp` and prove the COHERENT semantics on the REAL circuit: when
  the control fires, the controlled circuit's output register decodes mod `N` to `g^e mod N` (the exact
  full-width reconstruction).  Being a genuine controlled gate, it is the identity when the control is
  clear (inherited from `controlGate_applyNat`).

  This is a FLAG-CONTROLLED FIXED-`e` branch (the `e` value is baked into the body; the control is a
  single EXTERNAL flag qubit — there is NO exponent register decoded yet).  It is the reusable branch
  that a future equality-guard (`decodeExp = e`) will fire inside `selectGate` to build the full
  `|e⟩`-multiplexed oracle of `COHERENT_ORACLE_TARGET.md`.  It is NOT yet that oracle, NOT efficient,
  and NOT connected to QPE/masked success — see the audit note.

  Reuses `controlGate`/`controlGate_applyNat`/`wellTyped_avoids`, `gidney25ApproxModexp_wellTyped`,
  `fixedExpFullWidthExact_correct`, `applyNat_congr_lt` (frame), `gidney_target_val`/`target_idx`.
-/
import FormalRV.Shor.CFS.CoherentControl
import FormalRV.Shor.CFS.Gidney25ModexpUnitary

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open scoped BigOperators

/-- The value decoder `gidney_target_val` reads only the target qubits `target_idx i` (`i < n`), so it
    is invariant under any input change off those qubits. -/
theorem gidney_target_val_congr :
    ∀ (n : Nat) (F F' : Nat → Bool),
      (∀ i, i < n → F (target_idx i) = F' (target_idx i)) →
        gidney_target_val n F = gidney_target_val n F'
  | 0, _, _, _ => rfl
  | n + 1, F, F', h => by
      simp only [gidney_target_val]
      rw [gidney_target_val_congr n F F' (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n)]

/-- The coherently-CONTROLLED fixed-`e` welded modexp: `gidney25ApproxModexp` (exact full-width) lowered
    to fire only when the control qubit (`= gidney25Dim`, above the circuit) is set; ancilla `+1`. -/
noncomputable def coherentCtrlModexp (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits : Nat) : Gate :=
  controlGate (gidney25Dim accBits w bits numWin numP) (gidney25Dim accBits w bits numWin numP + 1)
    (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
      (∏ i : Fin numP, P i.val) (crtSteps P numP bits))

/-- The clean input with the control qubit SET (and the shared ancilla clean). -/
noncomputable def coherentCtrlInput (accBits w bits numWin numP : Nat) : Nat → Bool :=
  update (update (gidney25Input accBits w bits numWin 0)
    (gidney25Dim accBits w bits numWin numP) true) (gidney25Dim accBits w bits numWin numP + 1) false

theorem coherentCtrlInput_ctrl (accBits w bits numWin numP : Nat) :
    coherentCtrlInput accBits w bits numWin numP (gidney25Dim accBits w bits numWin numP) = true := by
  simp [coherentCtrlInput]

theorem coherentCtrlInput_anc (accBits w bits numWin numP : Nat) :
    coherentCtrlInput accBits w bits numWin numP (gidney25Dim accBits w bits numWin numP + 1) = false := by
  simp [coherentCtrlInput, update]

theorem coherentCtrlInput_agree (accBits w bits numWin numP : Nat) :
    ∀ p, p < gidney25Dim accBits w bits numWin numP →
      coherentCtrlInput accBits w bits numWin numP p = gidney25Input accBits w bits numWin 0 p := by
  intro p hp
  have h1 : p ≠ gidney25Dim accBits w bits numWin numP := by omega
  have h2 : p ≠ gidney25Dim accBits w bits numWin numP + 1 := by omega
  simp [coherentCtrlInput, update, h1, h2]

/-- **★ COHERENT CONTROL ON THE REAL GIDNEY MODEXP (basis value) ★.**  With its control qubit set, the
    controlled welded circuit's output register decodes mod `N` to exactly `g^e mod N` — the exact
    full-width CRT reconstruction, transported through `controlGate_applyNat`.  This is the BASIS-state
    (`Gate.applyNat`) action; the unitary (`uc_eval`) lift is `coherentCtrlModexp_uc_eval`.  A genuine
    FLAG-controlled circuit on the actual Gidney modexp (`e` baked into the body, control = one external
    flag — NO exponent register decoded here; that is `CoherentSelect`'s equality-guard). -/
theorem coherentCtrlModexp_fires (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hodd : ∀ i : Fin numP, Odd (P i.val))
    (hN : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (hLfit : ∏ i : Fin numP, P i.val ≤ 2 ^ accBits) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (coherentCtrlModexp P ainvss numP w bits numWin g N e m accBits)
          (coherentCtrlInput accBits w bits numWin numP)) % N
      = g ^ e % N := by
  have hsteps : ∀ t ∈ crtSteps P numP bits, t.1 < numP ∧ t.2.1 < bits := by
    intro t ht
    unfold crtSteps at ht
    rw [List.mem_flatMap] at ht
    obtain ⟨j, hj, ht⟩ := ht
    rw [List.mem_map] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    rw [List.mem_range] at hj hk
    exact ⟨hj, hk⟩
  have hbody_wt : Gate.WellTyped (gidney25Dim accBits w bits numWin numP)
      (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
        (∏ i : Fin numP, P i.val) (crtSteps P numP bits)) :=
    gidney25ApproxModexp_wellTyped P ainvss numP w bits numWin g N e m accBits
      (∏ i : Fin numP, P i.val) (crtSteps P numP bits) hnumP hw hbits haccBits hsteps
  -- coherent control collapses to the fixed-`e` body action (control set, ancilla clean).
  have hctrl : Gate.applyNat (coherentCtrlModexp P ainvss numP w bits numWin g N e m accBits)
        (coherentCtrlInput accBits w bits numWin numP)
      = Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
          (∏ i : Fin numP, P i.val) (crtSteps P numP bits))
          (coherentCtrlInput accBits w bits numWin numP) := by
    unfold coherentCtrlModexp
    rw [controlGate_applyNat (gidney25Dim accBits w bits numWin numP)
          (gidney25Dim accBits w bits numWin numP) (gidney25Dim accBits w bits numWin numP + 1)
          _ hbody_wt
          (wellTyped_avoids _ _ (le_refl _) _ hbody_wt)
          (wellTyped_avoids _ _ (Nat.le_succ _) _ hbody_wt) (by omega)
          _ (coherentCtrlInput_anc accBits w bits numWin numP)]
    exact if_pos (coherentCtrlInput_ctrl accBits w bits numWin numP)
  rw [hctrl]
  -- the body's output register is unchanged by the control/ancilla bits (frame) → fixed-`e` value.
  have htarget : gidney_target_val (accBits + 1)
        (Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
          (∏ i : Fin numP, P i.val) (crtSteps P numP bits))
          (coherentCtrlInput accBits w bits numWin numP))
      = gidney_target_val (accBits + 1)
        (Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
          (∏ i : Fin numP, P i.val) (crtSteps P numP bits))
          (gidney25Input accBits w bits numWin 0)) := by
    refine gidney_target_val_congr (accBits + 1) _ _ (fun i hi => ?_)
    have hti : target_idx i < gidney25Dim accBits w bits numWin numP := by
      have ht : target_idx i = 3 * i + 1 := rfl
      have hsp : accSpan accBits = 3 * accBits + 7 := by
        simp only [accSpan, loBase, adder_n_qubits]; omega
      have hge : accSpan accBits ≤ gidney25Dim accBits w bits numWin numP := by
        simp only [gidney25Dim]; exact Nat.le_add_right _ _
      omega
    exact applyNat_congr_lt (gidney25Dim accBits w bits numWin numP) _ hbody_wt _ _
      (coherentCtrlInput_agree accBits w bits numWin numP) (target_idx i) hti
  rw [htarget]
  exact fixedExpFullWidthExact_correct P ainvss numP w bits numWin g N e m accBits
    hw hbits haccBits hP hodd hN hm he hco hL hLfit

/-- `coherentCtrlModexp` is well-typed at `gidney25Dim + 2` (control + shared ancilla above the body). -/
theorem coherentCtrlModexp_wellTyped (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) :
    Gate.WellTyped (gidney25Dim accBits w bits numWin numP + 2)
      (coherentCtrlModexp P ainvss numP w bits numWin g N e m accBits) := by
  have hsteps : ∀ t ∈ crtSteps P numP bits, t.1 < numP ∧ t.2.1 < bits := by
    intro t ht
    unfold crtSteps at ht
    rw [List.mem_flatMap] at ht
    obtain ⟨j, hj, ht⟩ := ht
    rw [List.mem_map] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    rw [List.mem_range] at hj hk
    exact ⟨hj, hk⟩
  have hbody_wt := gidney25ApproxModexp_wellTyped P ainvss numP w bits numWin g N e m accBits
    (∏ i : Fin numP, P i.val) (crtSteps P numP bits) hnumP hw hbits haccBits hsteps
  unfold coherentCtrlModexp
  exact controlGate_wellTyped (gidney25Dim accBits w bits numWin numP + 2)
    (gidney25Dim accBits w bits numWin numP) (gidney25Dim accBits w bits numWin numP + 1)
    (by omega) (by omega) _ (wellTyped_mono _ (by omega) hbody_wt)
    (wellTyped_avoids _ _ (le_refl _) _ hbody_wt)
    (wellTyped_avoids _ _ (Nat.le_succ _) _ hbody_wt) (by omega)

/-- **UNITARY (`uc_eval`) LIFT of the coherent-controlled modexp.**  `uc_eval (Gate.toUCom dim C)` acts
    on EVERY basis state exactly as the Boolean circuit `Gate.applyNat C` — the standard
    `uc_eval_toUCom_acts_on_basis` bridge.  By linearity of `uc_eval` this is the genuine coherent
    (superposition) action of the one controlled circuit `C = coherentCtrlModexp`; combined with
    `coherentCtrlModexp_fires` it gives the unitary mapping the control-set input to a state whose
    output register decodes to `g^e mod N`. -/
theorem coherentCtrlModexp_uc_eval (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (f : Nat → Bool) :
    uc_eval (Gate.toUCom (gidney25Dim accBits w bits numWin numP + 2)
          (coherentCtrlModexp P ainvss numP w bits numWin g N e m accBits))
        * f_to_vec (gidney25Dim accBits w bits numWin numP + 2) f
      = f_to_vec (gidney25Dim accBits w bits numWin numP + 2)
          (Gate.applyNat (coherentCtrlModexp P ainvss numP w bits numWin g N e m accBits) f) :=
  uc_eval_toUCom_acts_on_basis _ _
    (coherentCtrlModexp_wellTyped P ainvss numP w bits numWin g N e m accBits
      hnumP hw hbits haccBits) f

/-- **Exact T-count of the coherent-controlled modexp** — the control lowering of the fixed-`e` body.
    (`controlTcount`: `CX→7`, `CCX→21`; the outer `|e⟩`-multiplex, when built, multiplies this by `2^m`,
    hence exponential — see the audit note.) -/
theorem coherentCtrlModexp_tcount (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits : Nat) :
    Gate.tcount (coherentCtrlModexp P ainvss numP w bits numWin g N e m accBits)
      = controlTcount (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
          (∏ i : Fin numP, P i.val) (crtSteps P numP bits)) := by
  unfold coherentCtrlModexp; exact controlGate_tcount _ _ _

/-! ## The coherent-controlled modexp weld passes the VERIFIER gate (axiom-clean). -/

#verify_clean gidney_target_val_congr
#verify_clean coherentCtrlModexp_fires
#verify_clean coherentCtrlModexp_wellTyped
#verify_clean coherentCtrlModexp_uc_eval
#verify_clean coherentCtrlModexp_tcount

end FormalRV.CFS

#verify_clean FormalRV.CFS.coherentCtrlInput_ctrl
#verify_clean FormalRV.CFS.coherentCtrlInput_anc
#verify_clean FormalRV.CFS.coherentCtrlInput_agree
