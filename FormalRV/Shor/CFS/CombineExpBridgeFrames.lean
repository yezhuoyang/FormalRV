/-
  FormalRV.Shor.CFS.CombineExpBridgeFrames — Milestone 7b: frame lemmas for the GAP-1 bridge capstone.

  Three `Avoids`-based frame lemmas the `hstage''` funext needs:
    * F1 `uncombineExp_preserves_below` — `uncombineExp` (= `Gate.reverse combineExp`) fixes every wire
      `< eBase` (via `Avoids` preserved by `Gate.reverse`);
    * F2 `coherentResidueVec_fixes_above` — `coherentResidueVec` fixes every wire STRICTLY above
      `gidney25Dim + M` (the shared control-ancilla sits at exactly `gidney25Dim + M`);
    * F3 `coherentResidueVec_congr_read` — inputs agreeing on the read band `[accSpan, gidney25Dim+M]`
      (INCLUSIVE — the ancilla is read at `gidney25Dim+M`) give equal outputs on the residue blocks.

  (Built + verified via a multi-agent workflow; no `sorry`/`admit`/`native_decide`.)
-/
import FormalRV.Shor.CFS.CombineExpBridge
import FormalRV.Shor.CFS.CoherentResidueFullwire
import FormalRV.Shor.CFS.GatherExp
import FormalRV.Shor.CFS.CoherentResidueClose
import FormalRV.Shor.CFS.CoherentResidueVecCorrect
import FormalRV.Arithmetic.GateShift
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRCondAdd

namespace FormalRV.CFS
open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Arithmetic (shiftGate)
open FormalRV.Shor.GidneyInPlace.GateReversible

/-! ============ F1 ============ -/

theorem reverse_avoids (q : Nat) : ∀ (g : Gate), Avoids q g → Avoids q (Gate.reverse g)
  | Gate.I, h => h
  | Gate.X _, h => h
  | Gate.CX _ _, h => h
  | Gate.CCX _ _ _, h => h
  | Gate.seq g₁ g₂, h => ⟨reverse_avoids q g₂ h.2, reverse_avoids q g₁ h.1⟩

theorem applyNat_reverse_avoids (q : Nat) (g : Gate) (f : Nat → Bool) (h : Avoids q g) :
    Gate.applyNat (Gate.reverse g) f q = f q :=
  applyNat_avoids q (Gate.reverse g) f (reverse_avoids q g h)

theorem sqir_prepareMaskedConstRead_avoids (q : Nat) : ∀ (bits q_start N flagPos : Nat),
    q < q_start → q ≠ flagPos → Avoids q (sqir_prepareMaskedConstRead bits q_start N flagPos)
  | 0, _, _, _, _, _ => trivial
  | bits+1, q_start, N, flagPos, hq, hf => by
      unfold sqir_prepareMaskedConstRead
      refine ⟨sqir_prepareMaskedConstRead_avoids q bits q_start N flagPos hq hf, ?_⟩
      cases N.testBit bits with
      | false => trivial
      | true => exact ⟨hf, by omega⟩

theorem cuccaro_maj_chain_avoids (q : Nat) : ∀ (n q_start : Nat), q < q_start →
    Avoids q (cuccaro_maj_chain n q_start)
  | 0, _, _ => trivial
  | n+1, q_start, hq => by
      unfold cuccaro_maj_chain cuccaro_MAJ
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩,
        cuccaro_maj_chain_avoids q n (q_start+2) (by omega)⟩

theorem cuccaro_uma_chain_reverse_avoids (q : Nat) : ∀ (n q_start : Nat), q < q_start →
    Avoids q (cuccaro_uma_chain_reverse n q_start)
  | 0, _, _ => trivial
  | n+1, q_start, hq => by
      unfold cuccaro_uma_chain_reverse cuccaro_UMA
      exact ⟨cuccaro_uma_chain_reverse_avoids q n (q_start+2) (by omega),
        ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem sqir_conditionalAddConstGate_avoids (q bits q_start N flagPos : Nat)
    (hq : q < q_start) (hf : q ≠ flagPos) :
    Avoids q (sqir_conditionalAddConstGate bits q_start N flagPos) := by
  unfold sqir_conditionalAddConstGate cuccaro_n_bit_adder_full
  exact ⟨sqir_prepareMaskedConstRead_avoids q bits q_start N flagPos hq hf,
         ⟨cuccaro_maj_chain_avoids q bits q_start hq, cuccaro_uma_chain_reverse_avoids q bits q_start hq⟩,
         sqir_prepareMaskedConstRead_avoids q bits q_start N flagPos hq hf⟩

theorem combineExpUpto_avoids (q M rBase nx ny d eBase : Nat)
    (hlayout : eBase + (nx + ny) ≤ rBase) (hq : q < eBase) :
    ∀ n, n ≤ nx + ny → Avoids q (combineExpUpto M rBase nx ny d eBase n)
  | 0, _ => trivial
  | n+1, hn => by
      have hsucc : combineExpUpto M rBase nx ny d eBase (n + 1)
          = Gate.seq (combineExpUpto M rBase nx ny d eBase n)
              (sqir_conditionalAddConstGate M rBase (combineWeight nx d n) (eBase + n)) := by
        unfold combineExpUpto; rw [List.range_succ, List.foldl_append]; rfl
      rw [hsucc]
      exact ⟨combineExpUpto_avoids q M rBase nx ny d eBase hlayout hq n (by omega),
        sqir_conditionalAddConstGate_avoids q M rBase (combineWeight nx d n) (eBase + n)
          (by omega) (by omega)⟩

theorem combineExp_avoids (q M rBase nx ny d eBase : Nat)
    (hlayout : eBase + (nx + ny) ≤ rBase) (hq : q < eBase) :
    Avoids q (combineExp M rBase nx ny d eBase) :=
  combineExpUpto_avoids q M rBase nx ny d eBase hlayout hq (nx + ny) (le_refl _)

/-- **(F1)**  `uncombineExp` preserves every wire strictly below `eBase`. -/
theorem uncombineExp_preserves_below (M rBase nx ny d eBase : Nat)
    (hlayout : eBase + (nx + ny) ≤ rBase) (f : Nat → Bool) (q : Nat) (hq : q < eBase) :
    Gate.applyNat (uncombineExp M rBase nx ny d eBase) f q = f q :=
  applyNat_reverse_avoids q (combineExp M rBase nx ny d eBase) f
    (combineExp_avoids q M rBase nx ny d eBase hlayout hq)

/-! ============ F2 / F3 shared ============ -/

theorem shiftGate_avoids (q b : Nat) (hb : b ≤ q) :
    ∀ (g : Gate), Avoids (q - b) g → Avoids q (shiftGate b g)
  | Gate.I, h => h
  | Gate.X _, h => by unfold shiftGate Avoids at *; omega
  | Gate.CX _ _, h => by unfold shiftGate Avoids at *; omega
  | Gate.CCX _ _ _, h => by unfold shiftGate Avoids at *; omega
  | Gate.seq g₁ g₂, h => ⟨shiftGate_avoids q b hb g₁ h.1, shiftGate_avoids q b hb g₂ h.2⟩

theorem shiftGate_avoids_below (q b : Nat) (hb : q < b) :
    ∀ (g : Gate), Avoids q (shiftGate b g)
  | Gate.I => trivial
  | Gate.X _ => by unfold shiftGate Avoids; omega
  | Gate.CX _ _ => by unfold shiftGate Avoids; omega
  | Gate.CCX _ _ _ => by unfold shiftGate Avoids; omega
  | Gate.seq g₁ g₂ => ⟨shiftGate_avoids_below q b hb g₁, shiftGate_avoids_below q b hb g₂⟩

theorem coherentResidueSeqUpto_avoids_bounded (w bits pj numWin g N eBase anc q : Nat) (ainv : Nat → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hq : modNMulFootprint w bits numWin ≤ q)
    (hqanc : q ≠ anc) :
    ∀ n, (∀ k, k < n → q ≠ eBase + k) →
      Avoids q (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n)
  | 0, _ => trivial
  | n + 1, hqflag => by
      have hsplit : coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv (n + 1)
          = Gate.seq (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv n)
              (coherentMulStep w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc) := by
        unfold coherentResidueSeqUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsplit]
      exact ⟨coherentResidueSeqUpto_avoids_bounded w bits pj numWin g N eBase anc q ainv hw hbits hq hqanc
          n (fun k hk => hqflag k (by omega)),
        coherentMulStep_avoids w bits (Mconst g N n % pj) (ainv n) pj numWin (eBase + n) anc q hw hbits
          hq (hqflag n (by omega)) hqanc⟩

theorem coherentResidueSeq_avoids_bounded (w bits pj numWin g N M eBase anc q : Nat) (ainv : Nat → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hq : modNMulFootprint w bits numWin ≤ q)
    (hqanc : q ≠ anc) (hqflag : ∀ k, k < M → q ≠ eBase + k) :
    Avoids q (coherentResidueSeq w bits pj numWin g N M eBase anc ainv) :=
  coherentResidueSeqUpto_avoids_bounded w bits pj numWin g N eBase anc q ainv hw hbits hq hqanc M hqflag

/-! ============ F2 ============ -/

theorem coherentResidueVecUpto_avoids (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (q : Nat) (hw : 0 < w) (hbits : numWin * w = bits)
    (hq : accSpan accBits + numP * residueWidth w bits numWin + M < q) :
    ∀ n, n ≤ numP → Avoids q (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
  | 0, _ => trivial
  | n+1, hn => by
      have hnP : n < numP := by omega
      have hsplit : coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf (n + 1)
          = Gate.seq (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
              (shiftGate (residueBlockBase accBits w bits numWin n)
                (coherentResidueSeq w bits (P n) numWin g N M
                  ((numP - n) * residueWidth w bits numWin)
                  ((numP - n) * residueWidth w bits numWin + M) (ainvOf n))) := by
        unfold coherentResidueVecUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsplit]
      refine ⟨coherentResidueVecUpto_avoids accBits w bits numWin g N M numP P ainvOf q hw hbits hq n (by omega), ?_⟩
      have hrw : residueWidth w bits numWin = modNMulFootprint w bits numWin := rfl
      have hrwpos : 0 < residueWidth w bits numWin := by unfold residueWidth; omega
      have hbb : residueBlockBase accBits w bits numWin n
          = accSpan accBits + n * residueWidth w bits numWin := rfl
      have hnle : n * residueWidth w bits numWin ≤ numP * residueWidth w bits numWin :=
        Nat.mul_le_mul_right _ (by omega)
      have heB : (numP - n) * residueWidth w bits numWin
          = numP * residueWidth w bits numWin - n * residueWidth w bits numWin := Nat.sub_mul numP n _
      have hge1 : residueWidth w bits numWin ≤ (numP - n) * residueWidth w bits numWin := by
        have : 1 * residueWidth w bits numWin ≤ (numP - n) * residueWidth w bits numWin :=
          Nat.mul_le_mul_right _ (by omega)
        simpa using this
      have hbble : residueBlockBase accBits w bits numWin n ≤ q := by rw [hbb]; omega
      have hdiff : (numP - n) * residueWidth w bits numWin + M
          < q - residueBlockBase accBits w bits numWin n := by rw [hbb, heB]; omega
      have hfootle : modNMulFootprint w bits numWin
          ≤ q - residueBlockBase accBits w bits numWin n := by rw [← hrw]; omega
      refine shiftGate_avoids q (residueBlockBase accBits w bits numWin n) hbble _
        (coherentResidueSeq_avoids_bounded w bits (P n) numWin g N M
          ((numP - n) * residueWidth w bits numWin)
          ((numP - n) * residueWidth w bits numWin + M)
          (q - residueBlockBase accBits w bits numWin n) (ainvOf n) hw hbits
          hfootle (by omega) (fun k hk => by omega))

/-- **(F2)**  `coherentResidueVec` fixes every wire strictly above `gidney25Dim + M`, on ARBITRARY `f`. -/
theorem coherentResidueVec_fixes_above (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (f : Nat → Bool) (q : Nat) (hw : 0 < w) (hbits : numWin * w = bits)
    (hq : gidney25Dim accBits w bits numWin numP + M < q) :
    Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) f q = f q :=
  applyNat_avoids q _ f
    (coherentResidueVecUpto_avoids accBits w bits numWin g N M numP P ainvOf q hw hbits
      (by rw [gidney25Dim] at hq; exact hq) numP (le_refl _))

/-! ============ F3 ============ -/

theorem coherentResidueVecUpto_avoids_below (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (q : Nat) (hq : q < accSpan accBits) :
    ∀ n, Avoids q (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
  | 0 => trivial
  | n+1 => by
      have hsplit : coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf (n + 1)
          = Gate.seq (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf n)
              (shiftGate (residueBlockBase accBits w bits numWin n)
                (coherentResidueSeq w bits (P n) numWin g N M
                  ((numP - n) * residueWidth w bits numWin)
                  ((numP - n) * residueWidth w bits numWin + M) (ainvOf n))) := by
        unfold coherentResidueVecUpto
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsplit]
      have hbb : residueBlockBase accBits w bits numWin n
          = accSpan accBits + n * residueWidth w bits numWin := rfl
      exact ⟨coherentResidueVecUpto_avoids_below accBits w bits numWin g N M numP P ainvOf q hq n,
        shiftGate_avoids_below q (residueBlockBase accBits w bits numWin n) (by rw [hbb]; omega) _⟩

/-- **(F3)**  `coherentResidueVec` reads only `[accSpan, gidney25Dim + M]` (INCLUSIVE).  Inputs agreeing
    on that band give equal outputs on the residue read band `[accSpan, gidney25Dim)`. -/
theorem coherentResidueVec_congr_read (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (f h : Nat → Bool) (hw : 0 < w) (hbits : numWin * w = bits)
    (hagree : ∀ p, accSpan accBits ≤ p → p ≤ gidney25Dim accBits w bits numWin numP + M → f p = h p)
    (q : Nat) (hq : accSpan accBits ≤ q) (hq2 : q < gidney25Dim accBits w bits numWin numP) :
    Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) f q
      = Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) h q := by
  set Q : Nat → Prop := fun p =>
    p < accSpan accBits ∨ gidney25Dim accBits w bits numWin numP + M < p with hQdef
  have havoidQ : ∀ p, Q p → Avoids p (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) := by
    intro p hp
    unfold coherentResidueVec
    rcases hp with hlo | hhi
    · exact coherentResidueVecUpto_avoids_below accBits w bits numWin g N M numP P ainvOf p hlo numP
    · exact coherentResidueVecUpto_avoids accBits w bits numWin g N M numP P ainvOf p hw hbits
        (by rw [gidney25Dim] at hhi; exact hhi) numP (le_refl _)
  have hagreeQ : ∀ p, ¬ Q p → f p = h p := by
    intro p hp
    rw [hQdef] at hp; push_neg at hp
    exact hagree p hp.1 hp.2
  have hnq : ¬ Q q := by rw [hQdef]; push_neg; exact ⟨hq, by rw [gidney25Dim] at hq2 ⊢; omega⟩
  exact applyNat_eq_of_avoids Q (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) f h
    havoidQ hagreeQ q hnq

/-! ============ Capstone sub-lemmas (toward hstage'') ============ -/

/-- `combineExp` avoids every wire in the band `[eBase+(nx+ny), rBase)` (above the flags, below the
    workspace) — the tightest frame between the `|x,y⟩` register and the accumulator. -/
theorem combineExpUpto_avoids_band (q M rBase nx ny d eBase : Nat)
    (hlo : eBase + (nx + ny) ≤ q) (hhi : q < rBase) :
    ∀ n, n ≤ nx + ny → Avoids q (combineExpUpto M rBase nx ny d eBase n)
  | 0, _ => trivial
  | n+1, hn => by
      have hsucc : combineExpUpto M rBase nx ny d eBase (n + 1)
          = Gate.seq (combineExpUpto M rBase nx ny d eBase n)
              (sqir_conditionalAddConstGate M rBase (combineWeight nx d n) (eBase + n)) := by
        unfold combineExpUpto; rw [List.range_succ, List.foldl_append]; rfl
      rw [hsucc]
      exact ⟨combineExpUpto_avoids_band q M rBase nx ny d eBase hlo hhi n (by omega),
        sqir_conditionalAddConstGate_avoids q M rBase (combineWeight nx d n) (eBase + n)
          (by omega) (by omega)⟩

theorem combineExp_avoids_band (q M rBase nx ny d eBase : Nat)
    (hlo : eBase + (nx + ny) ≤ q) (hhi : q < rBase) :
    Avoids q (combineExp M rBase nx ny d eBase) :=
  combineExpUpto_avoids_band q M rBase nx ny d eBase hlo hhi (nx + ny) (le_refl _)

/-- **★ `s2` = `residueVecInitState` on the read band ★.**  After `combineExp ; gatherExp` on the seed,
    the state agrees with the E-encoded `residueVecInitState` on the whole coherent-residue read band
    `[accSpan, gidney25Dim+M]` (blocks via transport; `|e⟩` via `combineExp_Ebit`+`gatherExp_at_dimBase`;
    the ancilla at `gidney25Dim+M` clean because `nx+ny ≤ M`).  This is the input to `coherentResidueVec`. -/
theorem s2_agrees_init (M rBase accBits w bits numWin numP nx ny d e s : Nat)
    (hlayout : gidney25Dim accBits w bits numWin numP + (nx + ny) ≤ rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : nx + ny ≤ M) (hM : 1 ≤ M) (he : e < 2 ^ (nx + ny)) (hwrap : combinedExp nx d e < 2 ^ M) :
    ∀ p, accSpan accBits ≤ p → p ≤ gidney25Dim accBits w bits numWin numP + M →
      Gate.applyNat (gatherExp M rBase (gidney25Dim accBits w bits numWin numP))
        (Gate.applyNat (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)) p
        = residueVecInitState accBits w bits numWin M numP (combinedExp nx d e) p := by
  intro p hlo hhi
  have hG25 : gidney25Dim accBits w bits numWin numP
      = accSpan accBits + numP * residueWidth w bits numWin := rfl
  by_cases hblk : p < gidney25Dim accBits w bits numWin numP
  · exact combineGather_seed_residue_region_transport M rBase accBits w bits numWin numP (nx + ny) e s
      (combinedExp nx d e) nx ny d hlayout hdisj p hlo hblk
  · obtain ⟨k, rfl⟩ : ∃ k, p = gidney25Dim accBits w bits numWin numP + k :=
      ⟨p - gidney25Dim accBits w bits numWin numP, by omega⟩
    rcases Nat.lt_or_ge k M with hklt | hkge
    · rw [gatherExp_at_dimBase M rBase (gidney25Dim accBits w bits numWin numP) hdisj _ k hklt,
          combineExp_seed_workspace_on_actual_seed M rBase nx ny d e accBits w bits numWin numP s
            hlayout (rBase + 2 * k + 1) (by omega) (by omega),
          combineExp_Ebit M rBase nx ny d e (gidney25Dim accBits w bits numWin numP) hM hlayout he hwrap
            k hklt]
      simp only [residueVecInitState]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    · have hkeq : k = M := by omega
      rw [gatherExp_outside M rBase (gidney25Dim accBits w bits numWin numP) hdisj _
            (gidney25Dim accBits w bits numWin numP + k) (fun j hj => ⟨by omega, by omega⟩),
          applyNat_avoids (gidney25Dim accBits w bits numWin numP + k) _ _
            (combineExp_avoids_band (gidney25Dim accBits w bits numWin numP + k) M rBase nx ny d
              (gidney25Dim accBits w bits numWin numP) (by omega) (by omega))]
      simp only [selectTruncSeedInput, residueVecInitState]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ============ Congruence infrastructure for the hstage'' capstone ============ -/

theorem SWAP_avoids (q a b : Nat) (ha : q ≠ a) (hb : q ≠ b) : Avoids q (SWAP a b) :=
  ⟨⟨ha, hb⟩, ⟨hb, ha⟩, ⟨ha, hb⟩⟩

theorem gatherExp_avoids_below (q M rBase dimBase : Nat) (hdisj : dimBase + M < rBase) (hq : q < dimBase) :
    Avoids q (gatherExp M rBase dimBase) := by
  unfold gatherExp
  suffices h : ∀ (l : List Nat) (G0 : Gate), Avoids q G0 →
      Avoids q (l.foldl (fun G k => Gate.seq G (SWAP (dimBase + k) (rBase + 2 * k + 1))) G0) by
    exact h (List.range M) Gate.I trivial
  intro l
  induction l with
  | nil => intro G0 h; exact h
  | cons k l ih =>
      intro G0 h
      exact ih _ ⟨h, SWAP_avoids q (dimBase + k) (rBase + 2 * k + 1) (by omega) (by omega)⟩

/-- `gatherExp` congruence: inputs agreeing on `≥ dimBase` give equal outputs there. -/
theorem gatherExp_congr_above (M rBase dimBase : Nat) (hdisj : dimBase + M < rBase) (f h : Nat → Bool)
    (hagree : ∀ p, dimBase ≤ p → f p = h p) (q : Nat) (hq : dimBase ≤ q) :
    Gate.applyNat (gatherExp M rBase dimBase) f q = Gate.applyNat (gatherExp M rBase dimBase) h q :=
  applyNat_eq_of_avoids (fun p => p < dimBase) (gatherExp M rBase dimBase) f h
    (fun p hp => gatherExp_avoids_below p M rBase dimBase hdisj hp) (fun p hp => hagree p (by omega)) q (by omega)

/-- `uncombineExp` congruence: inputs agreeing on `≥ eBase` give equal outputs there. -/
theorem uncombineExp_congr_above (M rBase nx ny d eBase : Nat) (hlayout : eBase + (nx + ny) ≤ rBase)
    (f h : Nat → Bool) (hagree : ∀ p, eBase ≤ p → f p = h p) (q : Nat) (hq : eBase ≤ q) :
    Gate.applyNat (uncombineExp M rBase nx ny d eBase) f q
      = Gate.applyNat (uncombineExp M rBase nx ny d eBase) h q :=
  applyNat_eq_of_avoids (fun p => p < eBase) (uncombineExp M rBase nx ny d eBase) f h
    (fun p hp => reverse_avoids p (combineExp M rBase nx ny d eBase)
      (combineExp_avoids p M rBase nx ny d eBase hlayout hp)) (fun p hp => hagree p (by omega)) q (by omega)

/-- Generalized F3 — the agreement band is inclusive up to `gidney25Dim+M`, conclusion for any
    `q ∈ [accSpan, gidney25Dim+M]`. -/
theorem coherentResidueVec_congr_read' (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (f h : Nat → Bool) (hw : 0 < w) (hbits : numWin * w = bits)
    (hagree : ∀ p, accSpan accBits ≤ p → p ≤ gidney25Dim accBits w bits numWin numP + M → f p = h p)
    (q : Nat) (hq : accSpan accBits ≤ q) (hq2 : q ≤ gidney25Dim accBits w bits numWin numP + M) :
    Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) f q
      = Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) h q := by
  refine applyNat_eq_of_avoids
    (fun p => p < accSpan accBits ∨ gidney25Dim accBits w bits numWin numP + M < p)
    (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) f h (fun p hp => ?_) (fun p hp => ?_) q
    (by push_neg; exact ⟨hq, hq2⟩)
  · unfold coherentResidueVec
    rcases hp with hlo | hhi
    · exact coherentResidueVecUpto_avoids_below accBits w bits numWin g N M numP P ainvOf p hlo numP
    · exact coherentResidueVecUpto_avoids accBits w bits numWin g N M numP P ainvOf p hw hbits
        (by rw [gidney25Dim] at hhi; exact hhi) numP (le_refl _)
  · push_neg at hp; exact hagree p hp.1 hp.2

/-- `coherentResidueVec` preserves every wire `≥ gidney25Dim`, on any input agreeing with the E-encoded
    `residueVecInitState` on the read band (only the residue blocks below `gidney25Dim` are modified). -/
theorem crv_preserves_above (accBits w bits numWin g N M numP : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (E : Nat) (s2 : Nat → Bool) (hw : 0 < w) (hbits : numWin * w = bits)
    (hnumP : 1 ≤ numP)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvOf j k < P j ∧ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hagree : ∀ p, accSpan accBits ≤ p → p ≤ gidney25Dim accBits w bits numWin numP + M →
      s2 p = residueVecInitState accBits w bits numWin M numP E p)
    (q : Nat) (hq : gidney25Dim accBits w bits numWin numP ≤ q) :
    Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) s2 q = s2 q := by
  have hG25 : gidney25Dim accBits w bits numWin numP
      = accSpan accBits + numP * residueWidth w bits numWin := rfl
  by_cases hqM : q ≤ gidney25Dim accBits w bits numWin numP + M
  · rw [coherentResidueVec_congr_read' accBits w bits numWin g N M numP P ainvOf s2
          (residueVecInitState accBits w bits numWin M numP E) hw hbits hagree q (by omega) hqM,
        (coherentResidueVec_correct accBits w bits numWin g N M numP P ainvOf E hw hbits hnumP hP).2
          q (by omega)]
    exact (hagree q (by omega) hqM).symm
  · exact coherentResidueVec_fixes_above accBits w bits numWin g N M numP P ainvOf s2 q hw hbits (by omega)

/-- **★ REGIONS (c)/(d): `s5 = seed` on `≥ gidney25Dim` ★.**  After the full stage
    `combineExp;gatherExp;coherentResidueVec;gatherExp;uncombineExp`, every wire `≥ gidney25Dim` (the
    `|e⟩` register + Cuccaro workspace) is restored to the seed: `s3 = s2` there (`coherentResidueVec`
    only touches the blocks), so `gatherExp` involutes `s2` back to `s1`, then `uncombineExp` reverse-
    cancels `combineExp`. -/
theorem s5_eq_seed_above (M rBase accBits w bits numWin numP nx ny d e s g N : Nat)
    (P : Nat → Nat) (ainvOf : Nat → Nat → Nat)
    (hlayout : gidney25Dim accBits w bits numWin numP + (nx + ny) ≤ rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : nx + ny ≤ M) (hM : 1 ≤ M) (he : e < 2 ^ (nx + ny)) (hwrap : combinedExp nx d e < 2 ^ M)
    (hw : 0 < w) (hbits : numWin * w = bits) (hnumP : 1 ≤ numP)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvOf j k < P j ∧ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (q : Nat) (hq : gidney25Dim accBits w bits numWin numP ≤ q) :
    Gate.applyNat (uncombineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
      (Gate.applyNat (gatherExp M rBase (gidney25Dim accBits w bits numWin numP))
        (Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
          (Gate.applyNat (gatherExp M rBase (gidney25Dim accBits w bits numWin numP))
            (Gate.applyNat (combineExp M rBase nx ny d (gidney25Dim accBits w bits numWin numP))
              (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s))))) q
      = selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s q := by
  set G25 := gidney25Dim accBits w bits numWin numP with hG25def
  set seed := selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s with hseeddef
  set s1 := Gate.applyNat (combineExp M rBase nx ny d G25) seed with hs1
  set s2 := Gate.applyNat (gatherExp M rBase G25) s1 with hs2
  set s3 := Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) s2 with hs3
  have hs3s2 : ∀ p, G25 ≤ p → s3 p = s2 p := by
    intro p hp
    rw [hs3]
    exact crv_preserves_above accBits w bits numWin g N M numP P ainvOf (combinedExp nx d e) s2 hw hbits
      hnumP hP (fun p' hlo hhi => by
        rw [hs2, hs1]
        exact s2_agrees_init M rBase accBits w bits numWin numP nx ny d e s hlayout hdisj hMle hM he
          hwrap p' hlo hhi) p hp
  have hK2 : ∀ p, G25 ≤ p → Gate.applyNat (gatherExp M rBase G25) s3 p = s1 p := by
    intro p hp
    rw [gatherExp_congr_above M rBase G25 hdisj s3 s2 hs3s2 p hp, hs2]
    exact congrFun (gatherExp_involution M rBase G25 hdisj s1) p
  rw [uncombineExp_congr_above M rBase nx ny d G25 hlayout _ s1 hK2 q hq]
  have hrc := uncombineExp_clean M rBase nx ny d G25 (rBase + 2 * M + 1) (le_refl _) (by omega) seed
  rw [Gate.applyNat_seq] at hrc
  rw [hs1]; exact congrFun hrc q

#verify_clean uncombineExp_preserves_below
#verify_clean coherentResidueVec_fixes_above
#verify_clean coherentResidueVec_congr_read
#verify_clean s2_agrees_init
#verify_clean s5_eq_seed_above

end FormalRV.CFS

#verify_clean FormalRV.CFS.reverse_avoids
#verify_clean FormalRV.CFS.applyNat_reverse_avoids
#verify_clean FormalRV.CFS.sqir_prepareMaskedConstRead_avoids
#verify_clean FormalRV.CFS.cuccaro_maj_chain_avoids
#verify_clean FormalRV.CFS.cuccaro_uma_chain_reverse_avoids
#verify_clean FormalRV.CFS.sqir_conditionalAddConstGate_avoids
#verify_clean FormalRV.CFS.combineExpUpto_avoids
#verify_clean FormalRV.CFS.combineExp_avoids
#verify_clean FormalRV.CFS.shiftGate_avoids
#verify_clean FormalRV.CFS.shiftGate_avoids_below
#verify_clean FormalRV.CFS.coherentResidueSeqUpto_avoids_bounded
#verify_clean FormalRV.CFS.coherentResidueSeq_avoids_bounded
#verify_clean FormalRV.CFS.coherentResidueVecUpto_avoids
#verify_clean FormalRV.CFS.coherentResidueVecUpto_avoids_below
#verify_clean FormalRV.CFS.combineExpUpto_avoids_band
#verify_clean FormalRV.CFS.combineExp_avoids_band
#verify_clean FormalRV.CFS.SWAP_avoids
#verify_clean FormalRV.CFS.gatherExp_avoids_below
#verify_clean FormalRV.CFS.gatherExp_congr_above
#verify_clean FormalRV.CFS.uncombineExp_congr_above
#verify_clean FormalRV.CFS.coherentResidueVec_congr_read'
#verify_clean FormalRV.CFS.crv_preserves_above
