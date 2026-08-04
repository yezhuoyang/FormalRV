/-
  FormalRV.Shor.CFS.Gidney25ModexpUnitary — the UNITARY (uc_eval) lift of the welded residue-controlled
  masked-dot-product skeleton `gidney25ApproxModexp`, on the SAME syntactic object whose `tcount` is
  the resource.

  This closes the pipeline the rest of the FormalRV Shor code uses:
      unitary semantic  (uc_eval (Gate.toUCom dim …))
        →  gate/basis semantic  (Gate.applyNat …)
        →  value  (decode of the masked-dot readout)
      +  resource  (tcount …)
  ALL on the one welded `Gate`.  It REUSES the exact bridge the Standard-Shor / CFS-residue pipeline
  uses (`uc_eval_toUCom_acts_on_basis`, the linearity lemma under `MultiplyCircuitProperty`/
  `ModMulImpl`), plus the shared well-typedness lemmas (`shiftGate_wellTyped`,
  `wellTyped_foldl_seq_range`, `windowedModNMulInPlaceSeq_wellTyped`,
  `controlledModAddConstGate_wellTyped`).  No new semantic infrastructure is defined.

  ⚠ SCOPE.  The headline `fixedExpFullWidthExact_weld` instantiates this skeleton with the EXACT
  `crtSteps` at a FULL-WIDTH accumulator for a FIXED `e` (readout mod `N` = `g^e mod N`) — it is NOT
  the paper's efficient/coherent oracle (no `|e⟩` register, no `f`-bit truncation, no windowed loop4;
  see `Gidney25ModexpExact` §5/§7).  The paper's truncated `Ṽ` uses `truncSteps`
  (`gidney25TruncModexp_readout`).
-/
import FormalRV.Shor.CFS.Gidney25ModexpExact
import FormalRV.Shor.CFS.ResidueUnitary
import FormalRV.Arithmetic.Correctness

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.BQAlgo.WindowedModNShor
open FormalRV.Arithmetic (shiftGate shiftGate_wellTyped)

/-! ## §1. Well-typedness of the welded circuit (reusing the shared `WellTyped` lemmas). -/

/-- `Gate.WellTyped` is monotone in the dimension (a routine structural induction). -/
theorem wellTyped_mono : ∀ (g : Gate) {d d' : Nat}, d ≤ d' → Gate.WellTyped d g → Gate.WellTyped d' g
  | Gate.I, _, _, h, hg => by simp only [Gate.WellTyped] at hg ⊢; omega
  | Gate.X _, _, _, h, hg => by simp only [Gate.WellTyped] at hg ⊢; omega
  | Gate.CX _ _, _, _, h, hg => by simp only [Gate.WellTyped] at hg ⊢; omega
  | Gate.CCX _ _ _, _, _, h, hg => by simp only [Gate.WellTyped] at hg ⊢; omega
  | Gate.seq g₁ g₂, _, _, h, hg => by
      exact ⟨wellTyped_mono g₁ h hg.1, wellTyped_mono g₂ h hg.2⟩

/-- The residue fold is well-typed in the `|P|`-register layout: each register `j` (the shifted
    windowed multiplier at base `j·width`) is well-typed at `(j+1)·width ≤ numP·width`. -/
theorem residueFold_wellTyped (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m : Nat) (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) :
    Gate.WellTyped (numP * residueWidth w bits numWin)
      (residueFold P ainvss numP w bits numWin g N e m) := by
  have hwid : 0 < residueWidth w bits numWin := by unfold residueWidth; omega
  refine wellTyped_foldl_seq_range _ numP (numP * residueWidth w bits numWin)
    (Nat.mul_pos hnumP hwid) (fun j hj => ?_)
  -- register `j` at base `j·width`: `shiftGate (j·width) (windowed multiplier)`.
  have hshift : Gate.WellTyped (j * residueWidth w bits numWin + residueWidth w bits numWin)
      (shiftGate (j * residueWidth w bits numWin)
        (windowedModNMulInPlaceSeq w bits (P j) numWin (residueConst g N (P j) e) (ainvss j) m)) :=
    shiftGate_wellTyped (j * residueWidth w bits numWin) (residueWidth w bits numWin) _
      (windowedModNMulInPlaceSeq_wellTyped w bits (P j) numWin (residueConst g N (P j) e) (ainvss j) m
        (residueWidth w bits numWin) hw hbits (by unfold residueWidth; exact le_refl _))
  exact wellTyped_mono _ (by
    have : (j + 1) * residueWidth w bits numWin ≤ numP * residueWidth w bits numWin :=
      Nat.mul_le_mul_right _ (by omega)
    calc j * residueWidth w bits numWin + residueWidth w bits numWin
        = (j + 1) * residueWidth w bits numWin := by ring
      _ ≤ numP * residueWidth w bits numWin := this) hshift

/-- One routed loop4 step is well-typed at any dimension holding the accumulator (`loBase+2`), the
    flag, and the residue-bit control `srcCtrl` (above the accumulator). -/
theorem loop4StepRouted_wellTyped (accBits Q c srcCtrl dim : Nat) (haccBits : 1 ≤ accBits)
    (hdim : loBase accBits + 2 ≤ dim) (hsrc : loBase accBits < srcCtrl) (hsrcdim : srcCtrl < dim) :
    Gate.WellTyped dim (loop4StepRouted accBits Q c srcCtrl) := by
  have hcm : Gate.WellTyped dim
      (controlledModAddConstGate accBits Q c (loBase accBits) (loBase accBits + 1)) :=
    wellTyped_mono _ (by omega)
      (controlledModAddConstGate_wellTyped accBits Q c (loBase accBits) (loBase accBits + 1)
        haccBits (by unfold loBase; exact le_refl _) (Nat.lt_succ_self _))
  have hcx : Gate.WellTyped dim (Gate.CX srcCtrl (loBase accBits)) :=
    ⟨hsrcdim, by omega, by omega⟩
  exact ⟨hcx, hcm, hcx⟩

/-- The routed loop4 accumulation is well-typed when every step's control sits above the accumulator
    and below the dimension. -/
theorem loop4Routed_wellTyped (accBits Q dim : Nat) (steps : List (Nat × Nat)) (haccBits : 1 ≤ accBits)
    (hdim : loBase accBits + 2 ≤ dim)
    (hsteps : ∀ s ∈ steps, loBase accBits < s.1 ∧ s.1 < dim) :
    Gate.WellTyped dim (loop4Routed accBits Q steps) := by
  unfold loop4Routed
  induction steps using List.reverseRecOn with
  | nil => simp only [List.foldl_nil, Gate.WellTyped]; omega
  | append_singleton ss s ih =>
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      refine ⟨ih (fun s' hs' => hsteps s' (List.mem_append.mpr (Or.inl hs'))), ?_⟩
      have hs := hsteps s (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
      exact loop4StepRouted_wellTyped accBits Q s.2 s.1 dim haccBits hdim hs.1 hs.2

/-- The full-circuit dimension: the `(accBits+1)`-accumulator region below, then the `|P|` residue
    registers above. -/
def gidney25Dim (accBits w bits numWin numP : Nat) : Nat :=
  accSpan accBits + numP * residueWidth w bits numWin

/-- **The welded masked-dot skeleton is well-typed** at `gidney25Dim` (generic in `steps`).  Composes
    the shifted residue fold (`residueFold_wellTyped` + `shiftGate_wellTyped`) with the routed loop4
    accumulation (`loop4Routed_wellTyped`), whose residue-bit controls all lie within
    `[accSpan, gidney25Dim)`. -/
theorem gidney25ApproxModexp_wellTyped (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits Q : Nat) (steps : List (Nat × Nat × Nat))
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hsteps : ∀ t ∈ steps, t.1 < numP ∧ t.2.1 < bits) :
    Gate.WellTyped (gidney25Dim accBits w bits numWin numP)
      (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps) := by
  unfold gidney25ApproxModexp gidney25Dim
  refine ⟨shiftGate_wellTyped (accSpan accBits) (numP * residueWidth w bits numWin) _
      (residueFold_wellTyped P ainvss numP w bits numWin g N e m hnumP hw hbits), ?_⟩
  refine loop4Routed_wellTyped accBits Q _ _ haccBits (by unfold accSpan; omega) (fun s hs => ?_)
  rw [List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨htj, htk⟩ := hsteps t ht
  have hwid : (1 + 2 * w + (2 * bits + 1) + t.2.1) < residueWidth w bits numWin := by
    unfold residueWidth; omega
  have hmul : (t.1 + 1) * residueWidth w bits numWin ≤ numP * residueWidth w bits numWin :=
    Nat.mul_le_mul_right _ htj
  have hsucc : (t.1 + 1) * residueWidth w bits numWin
      = t.1 * residueWidth w bits numWin + residueWidth w bits numWin := Nat.succ_mul _ _
  refine ⟨?_, ?_⟩
  · show loBase accBits < resBitIdx accBits w bits numWin t.1 t.2.1
    unfold resBitIdx accSpan; omega
  · show resBitIdx accBits w bits numWin t.1 t.2.1 < accSpan accBits + numP * residueWidth w bits numWin
    unfold resBitIdx; omega

/-! ## §2. The unitary lift (reusing `uc_eval_toUCom_acts_on_basis`). -/

/-- **The Gate → unitary lift for the welded masked-dot skeleton** (generic in `steps`).  `uc_eval
    (Gate.toUCom dim …)` acts on every basis state exactly as the Boolean circuit `Gate.applyNat` — the
    SAME `uc_eval_toUCom_acts_on_basis` bridge the Standard-Shor `MultiplyCircuitProperty` pipeline
    uses, at the full circuit dimension `gidney25Dim`. -/
theorem gidney25Modexp_uc_eval (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits Q : Nat) (steps : List (Nat × Nat × Nat))
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hsteps : ∀ t ∈ steps, t.1 < numP ∧ t.2.1 < bits) (f : Nat → Bool) :
    uc_eval (Gate.toUCom (gidney25Dim accBits w bits numWin numP)
          (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps))
        * f_to_vec (gidney25Dim accBits w bits numWin numP) f
      = f_to_vec (gidney25Dim accBits w bits numWin numP)
          (Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps) f) :=
  uc_eval_toUCom_acts_on_basis _ _
    (gidney25ApproxModexp_wellTyped P ainvss numP w bits numWin g N e m accBits Q steps
      hnumP hw hbits haccBits hsteps) f

/-! ## §3. The fixed-exponent full-width exact weld — unitary + value + resource on ONE circuit. -/

/-- **FIXED-EXPONENT FULL-WIDTH EXACT WELD (unitary · value · resource) on ONE syntactic gate.**
    ⚠ NOT the paper's efficient modexp oracle (see the scoping note on `fixedExpFullWidthExact_correct`
    in `Gidney25ModexpExact`): `e` is a FIXED `Nat` parameter (no `|e⟩` register), the accumulator is
    FULL WIDTH (`Q = L = ∏P`, `accBits ≳ len L`, not `f = 33`), and loop4 is one-add-per-bit (not the
    paper's windowed loop4).

    What IS proven — on the ONE welded gate `gidney25ApproxModexp` (residue fold ⋈ loop4), all three
    faces on the SAME object, through the standard FormalRV pipeline (unitary → gate/basis via
    `uc_eval_toUCom_acts_on_basis`):

      (I)  **UNITARY SEMANTIC** — `uc_eval (Gate.toUCom dim gate) · |input⟩ = |Gate.applyNat gate input⟩`
           (the circuit's unitary maps the clean encoded input basis state to its Boolean image);
      (II) **VALUE** — decoding that image's output register mod `N` gives `g^e mod N` (exactly);
      (III) **RESOURCE** — the exact T-count of that same gate, `residue fold + loop4`.

    Conjecture-free.  No bespoke semantic infrastructure: reuses the residue/CRT verification, the
    loop4 accumulator, and the shared `uc_eval`/`WellTyped`/`tcount` machinery. -/
theorem fixedExpFullWidthExact_weld (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hodd : ∀ i : Fin numP, Odd (P i.val))
    (hN : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (hLfit : ∏ i : Fin numP, P i.val ≤ 2 ^ accBits) :
    -- (I) unitary semantic maps the clean input to its Boolean image
    (uc_eval (Gate.toUCom (gidney25Dim accBits w bits numWin numP)
          (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
            (∏ i : Fin numP, P i.val) (crtSteps P numP bits)))
        * f_to_vec (gidney25Dim accBits w bits numWin numP) (gidney25Input accBits w bits numWin 0)
      = f_to_vec (gidney25Dim accBits w bits numWin numP)
          (Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
              (∏ i : Fin numP, P i.val) (crtSteps P numP bits))
            (gidney25Input accBits w bits numWin 0)))
    -- (II) the output register decodes mod N to g^e mod N
    ∧ (gidney_target_val (accBits + 1)
          (Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
              (∏ i : Fin numP, P i.val) (crtSteps P numP bits))
            (gidney25Input accBits w bits numWin 0)) % N
        = g ^ e % N)
    -- (III) exact T-count on the same gate
    ∧ (tcount (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
          (∏ i : Fin numP, P i.val) (crtSteps P numP bits))
        = tcount (residueFold P ainvss numP w bits numWin g N e m)
          + (crtSteps P numP bits).length * (70 * (accBits + 1) + 14)) := by
  have hvalid := fun t ht =>
    crtSteps_valid P numP bits (fun j hj => (hP j hj).1) hodd hco t ht
  refine ⟨?_, ?_, ?_⟩
  · exact gidney25Modexp_uc_eval P ainvss numP w bits numWin g N e m accBits
      (∏ i : Fin numP, P i.val) (crtSteps P numP bits) hnumP hw hbits haccBits
      (fun t ht => ⟨(hvalid t ht).1, (hvalid t ht).2.1⟩) (gidney25Input accBits w bits numWin 0)
  · exact fixedExpFullWidthExact_correct P ainvss numP w bits numWin g N e m accBits
      hw hbits haccBits hP hodd hN hm he hco hL hLfit
  · exact gidney25ApproxModexp_tcount P ainvss numP w bits numWin g N e m accBits
      (∏ i : Fin numP, P i.val) haccBits (crtSteps P numP bits)

end FormalRV.CFS

#verify_clean FormalRV.CFS.wellTyped_mono
#verify_clean FormalRV.CFS.residueFold_wellTyped
#verify_clean FormalRV.CFS.loop4StepRouted_wellTyped
#verify_clean FormalRV.CFS.loop4Routed_wellTyped
#verify_clean FormalRV.CFS.gidney25ApproxModexp_wellTyped
#verify_clean FormalRV.CFS.gidney25Modexp_uc_eval
#verify_clean FormalRV.CFS.fixedExpFullWidthExact_weld
