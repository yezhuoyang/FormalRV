/-
  FormalRV.Shor.GidneyControlledInPlace — a LOCAL-control controlled IN-PLACE Gidney modular
  multiplier `cGcMulInPlace` (`x ↦ (a·x) mod N` when the local control is on; when off, the CGCInv
  invariant is PRESERVED — NOT a proven raw identity `applyNat … g = g`, see `cGcMulInPlace_false`),
  built on the out-of-place `cGcMul` (from `GidneyControlledStep`) + a CONTROLLED (Fredkin) swap.
  ════════════════════════════════════════════════════════════════════════════════════════════

  The auditor's critical point: `cGcMul` is only a controlled OUT-OF-PLACE accumulate
  (`acc ↦ acc + a·y mod N`).  The in-place multiplier is the Bennett `mul(a) ; swap ; mul(N−ainv)`;
  the swap MUST be controlled — an unconditional swap would run even when the control is off and
  corrupt the control-false branch.  So we build `cGcSwap`, a Fredkin (CSWAP) cascade gated on the
  LOCAL control `cGcLocalCtrl`: it swaps the accumulator/target register with the y-register when the
  control is on, and is the IDENTITY on the whole state when the control is off.

  All results are BASIS-LEVEL (`EGate.applyNat` on one `f : Nat → Bool`).  `cGcLocalCtrl` is a LOCAL
  gadget ancilla, NOT a QPE wire (see `GidneyControlledStep`).  Resource counts are CONSERVATIVE (the
  underlying `cGcMul` uses two lookups per window — not the paper's single-lookup accounting).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyControlledStep
import FormalRV.Shor.GidneyCheapModMulInPlace
import FormalRV.Shor.ControlledSwap
import FormalRV.Shor.GidneyControlledAncWidth

namespace FormalRV.Shor.GidneyControlledInPlace

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg
open FormalRV.Shor.GidneyRunwayMul
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyCheapModMulInPlace
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyCheapControlledModMul
open FormalRV.Shor.ControlledSwap
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.EGateToUnitaryBridge
open FormalRV.Arithmetic.ModularAdder.GidneyModAddRegWellTyped

/-! ## §1–2. The reusable Fredkin controlled-swap `cSwapPair` / `cSwapCascade` (with true/false
    laws + counts) now lives in `FormalRV.Shor.ControlledSwap` — opened above. -/

/-! ## §3. The gadget swap `cGcSwap` (acc↔y, gated on the local control) and its transport. -/

/-- The controlled acc↔y swap at the `cGc` layout: Fredkin cascade swapping the accumulator/target
    register (`target_idx ·`) with the y-register (`gcYBase bits + ·`), gated on `cGcLocalCtrl`. -/
def cGcSwap (w bits numWin : Nat) : Gate :=
  cSwapCascade (cGcLocalCtrl w bits numWin) target_idx (fun k => gcYBase bits + k) bits

private theorem cGcSwap_hu (w n numWin : Nat) (hbw : numWin * w = n + 1) :
    ∀ i, i < n + 1 → cGcLocalCtrl w (n + 1) numWin ≠ target_idx i := fun i hi => by
  simp only [cGcLocalCtrl, gcCtrl, gcYBase, target_idx, adder_n_qubits]; omega
private theorem cGcSwap_hv (w n numWin : Nat) (hbw : numWin * w = n + 1) :
    ∀ i, i < n + 1 → cGcLocalCtrl w (n + 1) numWin ≠ gcYBase (n + 1) + i := fun i hi => by
  simp only [cGcLocalCtrl, gcCtrl, gcYBase]; omega
private theorem cGcSwap_huv (n : Nat) :
    ∀ i k, i < n + 1 → k < n + 1 → target_idx i ≠ gcYBase (n + 1) + k := fun i k _ _ => by
  simp only [target_idx, gcYBase, adder_n_qubits]; omega

/-- **Local control ON ⟹ swap** — on a `CGCInv Y A 1` state, `cGcSwap` exchanges the accumulator
    value `A` and the y-register value `Y` (both `< 2^bits`); the local control, Babbush root, source
    register, read/carry/flag/AND-ancillas are all untouched.  (Fredkin fires because `cval = 1`.) -/
theorem cGcSwap_transport_true (w n numWin Y A : Nat)
    (hbw : numWin * w = n + 1) (hY : Y < 2 ^ (n + 1)) (hA : A < 2 ^ (n + 1))
    (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin Y A 1 g) :
    CGCInv w (n + 1) numWin A Y 1 (EGate.applyNat (EGate.base (cGcSwap w (n + 1) numWin)) g) := by
  obtain ⟨⟨hblock, hflag, hy, hanc, hctrl⟩, hlc, hsrc⟩ := hg
  set bits := n + 1 with hbits
  have hlc_true : g (cGcLocalCtrl w bits numWin) = true := by simp [hlc]
  obtain ⟨hsw_uv, hsw_vu, hsw_frame⟩ :=
    cSwapCascade_true (cGcLocalCtrl w bits numWin) target_idx (fun k => gcYBase bits + k) g hlc_true
      bits (cGcSwap_hu w n numWin hbw) (cGcSwap_hv w n numWin hbw)
      (fun i k _ _ h => by simp only [target_idx] at h; omega)
      (fun i k _ _ h => by have h' : gcYBase bits + i = gcYBase bits + k := h; omega)
      (cGcSwap_huv n)
  show CGCInv w bits numWin A Y 1
    (Gate.applyNat (cSwapCascade (cGcLocalCtrl w bits numWin) target_idx
      (fun k => gcYBase bits + k) bits) g)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q hq
    by_cases hqtgt : ∃ i, i < bits ∧ q = target_idx i
    · obtain ⟨i, hi, rfl⟩ := hqtgt
      rw [hsw_uv i hi, hy i (by omega), adder_input_F_at_target,
          decide_eq_true (show i < bits + 1 by omega), Bool.true_and]
    · simp only [not_exists, not_and] at hqtgt
      rw [hsw_frame q (fun i hi => ⟨hqtgt i hi, by simp only [gcYBase]; omega⟩), hblock q hq]
      exact adder_input_F_eq_off_target bits A Y q hq hqtgt hA hY
  · rw [hsw_frame (gcFlag bits) (fun i hi => ⟨by simp only [gcFlag, target_idx, adder_n_qubits]; omega,
        by simp only [gcFlag, gcYBase, adder_n_qubits]; omega⟩)]; exact hflag
  · intro k hk
    rw [hsw_vu k (by omega), hblock (target_idx k) (by simp only [target_idx, adder_n_qubits]; omega),
        adder_input_F_at_target, decide_eq_true (show k < bits + 1 by omega), Bool.true_and]
  · intro i hi
    rw [hsw_frame (gcCAnc w bits numWin i) (fun j hj => ⟨by simp only [gcCAnc, target_idx, gcYBase, adder_n_qubits]; omega,
        by simp only [gcCAnc, gcYBase]; omega⟩)]; exact hanc i hi
  · rw [hsw_frame (gcCtrl w bits numWin) (fun j hj => ⟨by simp only [gcCtrl, target_idx, gcYBase, adder_n_qubits]; omega,
        by simp only [gcCtrl, gcYBase]; omega⟩)]; exact hctrl
  · rw [hsw_frame (cGcLocalCtrl w bits numWin) (fun j hj => ⟨by simp only [cGcLocalCtrl, gcCtrl, target_idx, gcYBase, adder_n_qubits]; omega,
        by simp only [cGcLocalCtrl, gcCtrl, gcYBase]; omega⟩)]; exact hlc
  · intro i hi
    rw [hsw_frame (srcA_idx (cGcLocalCtrl w bits numWin) i) (fun j hj => ⟨by simp only [srcA_idx, cGcLocalCtrl, gcCtrl, target_idx, gcYBase, adder_n_qubits]; omega,
        by simp only [srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase]; omega⟩)]; exact hsrc i hi

/-- **Local control OFF ⟹ identity** — with `g cGcLocalCtrl = false`, `cGcSwap` is a LITERAL identity
    (`applyNat … g = g`) on the whole state.  (The swap is a pure reversible Fredkin cascade — this is
    a genuine identity; used for the exact-identity in-place false branch.) -/
theorem cGcSwap_false_id (w n numWin : Nat) (hbw : numWin * w = n + 1)
    (g : Nat → Bool) (hlc : g (cGcLocalCtrl w (n + 1) numWin) = false) :
    Gate.applyNat (cGcSwap w (n + 1) numWin) g = g :=
  cSwapCascade_false (cGcLocalCtrl w (n + 1) numWin) target_idx (fun k => gcYBase (n + 1) + k) g hlc
    (n + 1) (cGcSwap_hu w n numWin hbw) (cGcSwap_hv w n numWin hbw)
    (fun i hi => by simp only [target_idx, gcYBase, adder_n_qubits]; omega)

/-! ## §4. The controlled IN-PLACE multiplier `cGcMulInPlace` and its true / false laws. -/

/-- **The LOCAL-control controlled in-place cheap modular multiplier.**  Bennett
    `cGcMul(a) ; cGcSwap ; cGcMul(N−ainv)` with the CONTROLLED (Fredkin) swap.  Local control ON:
    `x ↦ (a·x) mod N` (`cGcMulInPlace_true`); local control OFF: the `CGCInv` invariant is PRESERVED
    (`cGcMulInPlace_false`) — the swap does not fire, but this is invariant-preservation, NOT a proven
    raw identity `applyNat … g = g`. -/
def cGcMulInPlace (w bits a ainv N numWin : Nat) : EGate :=
  EGate.seq (EGate.seq (cGcMul w bits a N numWin) (EGate.base (cGcSwap w bits numWin)))
    (cGcMul w bits (N - ainv) N numWin)

/-- Whole `cGcMul` (control ON) from `CGCInv … acc₀ 1`: the accumulator nets `(acc₀ + a·y) mod N`. -/
theorem cGcMul_GCInv_from_acc (w n a N numWin y acc0 : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hacc0 : acc0 < N) (hy : y < (2 ^ w) ^ numWin)
    (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin y acc0 1 g) :
    CGCInv w (n + 1) numWin y ((acc0 + a * y) % N) 1
      (EGate.applyNat (cGcMul w (n + 1) a N numWin) g) := by
  have h := cGcInv_fold_true w n a N numWin y acc0 hw hN hN2 hbw hacc0 g hg numWin (le_refl _)
  rwa [WindowedArith.windowedLookupFold_modProductAdd a N w numWin y acc0 hacc0 hy] at h

/-- **★ CONTROL-TRUE IN-PLACE VALUE ★** — from `CGCInv x 0 1`, the local-controlled in-place
    multiplier lands `(a·x) mod N` in the y-register and clears the accumulator/scratch:
    `CGCInv ((a·x)%N) 0 1`.  (Mirrors `gcMulInPlace_value`, with the CONTROLLED swap.) -/
theorem cGcMulInPlace_true (w n a ainv N numWin x : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (hx : x < N) (hainv : ainv < N) (h_inv : a * ainv % N = 1)
    (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin x 0 1 g) :
    CGCInv w (n + 1) numWin ((a * x) % N) 0 1
      (EGate.applyNat (cGcMulInPlace w (n + 1) a ainv N numWin) g) := by
  have hpow : (2 ^ w) ^ numWin = 2 ^ (n + 1) := by rw [← pow_mul, Nat.mul_comm w numWin, hbw]
  have hxlt2 : x < 2 ^ (n + 1) := lt_of_lt_of_le hx hN2
  have hx_pow : x < (2 ^ w) ^ numWin := by rw [hpow]; exact hxlt2
  have h1 := cGcMul_GCInv_from_acc w n a N numWin x 0 hw hN hN2 hbw hN hx_pow g hg
  rw [Nat.zero_add] at h1
  set P := (a * x) % N with hP
  have hPlt : P < N := by rw [hP]; exact Nat.mod_lt _ hN
  have hPlt2 : P < 2 ^ (n + 1) := lt_of_lt_of_le hPlt hN2
  have hP_pow : P < (2 ^ w) ^ numWin := by rw [hpow]; exact hPlt2
  have h2 := cGcSwap_transport_true w n numWin x P hbw hxlt2 hPlt2 _ h1
  have h3 := cGcMul_GCInv_from_acc w n (N - ainv) N numWin P x hw hN hN2 hbw hx hP_pow _ h2
  have hclean : (x + (N - ainv) * P) % N = 0 := by
    rw [hP]; exact mod_inv_cancel_identity a ainv N x hN hx hainv h_inv
  rw [hclean] at h3
  show CGCInv w (n + 1) numWin P 0 1
    (EGate.applyNat (cGcMul w (n + 1) (N - ainv) N numWin)
      (EGate.applyNat (EGate.base (cGcSwap w (n + 1) numWin))
        (EGate.applyNat (cGcMul w (n + 1) a N numWin) g)))
  exact h3

/-- **★ CONTROL-FALSE IN-PLACE (invariant form) ★** — from `CGCInv x 0 0`, the invariant `CGCInv x 0 0`
    is PRESERVED: the y-register value `x`, the accumulator `0`, the local control, Babbush root, and
    every scratch register (source / read / carry / flag / AND-ancillas) are preserved/clean.  Both
    `cGcMul` passes preserve the invariant, and the CONTROLLED swap is the identity when off.
    NOTE: this is invariant-preservation, NOT a proven literal identity `applyNat … g = g` on the raw
    state function.  (A raw identity would need an `EGate.boundedBy` tower for `unaryQROMPos` plus
    pinning the adder slack slots `{3·(bits+1), 3·(bits+1)+1}` that `CGCInv` leaves free — not built.
    The ENCODED false branch instead gets identity on the encoded input via this invariant + the
    encode round-trip.) -/
theorem cGcMulInPlace_false (w n a ainv N numWin x : Nat)
    (hw : 0 < w) (hN : 0 < N) (hN2 : N ≤ 2 ^ (n + 1)) (hbw : numWin * w = n + 1)
    (g : Nat → Bool) (hg : CGCInv w (n + 1) numWin x 0 0 g) :
    CGCInv w (n + 1) numWin x 0 0 (EGate.applyNat (cGcMulInPlace w (n + 1) a ainv N numWin) g) := by
  have h1 := cGcInv_fold_false w n a N numWin x 0 hw hN hN2 hbw hN g hg numWin (le_refl _)
  have hlc_false : EGate.applyNat (cGcMul w (n + 1) a N numWin) g (cGcLocalCtrl w (n + 1) numWin)
      = false := by obtain ⟨_, hlc, _⟩ := h1; simpa using hlc
  have hswap : EGate.applyNat (EGate.base (cGcSwap w (n + 1) numWin))
      (EGate.applyNat (cGcMul w (n + 1) a N numWin) g)
      = EGate.applyNat (cGcMul w (n + 1) a N numWin) g :=
    cGcSwap_false_id w n numWin hbw _ hlc_false
  show CGCInv w (n + 1) numWin x 0 0
    (EGate.applyNat (cGcMul w (n + 1) (N - ainv) N numWin)
      (EGate.applyNat (EGate.base (cGcSwap w (n + 1) numWin))
        (EGate.applyNat (cGcMul w (n + 1) a N numWin) g)))
  rw [hswap]
  exact cGcInv_fold_false w n (N - ainv) N numWin x 0 hw hN hN2 hbw hN _ h1 numWin (le_refl _)

/-! ## §5. Exact (CONSERVATIVE) resource count on the folded in-place object. -/

/-- **Toffoli count of the controlled in-place multiplier** — `2·numWin·(2·(2^w−1)+3·(bits+1)) + bits`:
    TWO controlled out-of-place passes (each `numWin·(2·(2^w−1)+3·(bits+1))`) plus the `bits`-Toffoli
    Fredkin swap.  CONSERVATIVE (two lookups per window; NOT the paper's single-lookup accounting). -/
theorem toffoli_cGcMulInPlace (w n a ainv N numWin : Nat) :
    EGate.toffoli (cGcMulInPlace w (n + 1) a ainv N numWin)
      = 2 * (numWin * (2 * (2 ^ w - 1) + 3 * (n + 2))) + (n + 1) := by
  have htc : EGate.tcount (cGcMulInPlace w (n + 1) a ainv N numWin)
      = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n + 2))) + 7 * (n + 1) := by
    show EGate.tcount (cGcMulN w (n + 1) a N numWin numWin)
        + EGate.tcount (EGate.base (cGcSwap w (n + 1) numWin))
        + EGate.tcount (cGcMulN w (n + 1) (N - ainv) N numWin numWin)
      = 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n + 2))) + 7 * (n + 1)
    have hsw : EGate.tcount (EGate.base (cGcSwap w (n + 1) numWin)) = 7 * (n + 1) := by
      show Gate.tcount (cSwapCascade (cGcLocalCtrl w (n + 1) numWin) target_idx
        (fun k => gcYBase (n + 1) + k) (n + 1)) = 7 * (n + 1)
      rw [tcount_cSwapCascade]
    rw [tcount_cGcMulN, tcount_cGcMulN, hsw]; ring
  unfold EGate.toffoli
  rw [htc, show 2 * (numWin * (14 * (2 ^ w - 1) + 21 * (n + 2))) + 7 * (n + 1)
        = (2 * (numWin * (2 * (2 ^ w - 1) + 3 * (n + 2))) + (n + 1)) * 7 by ring,
      Nat.mul_div_cancel _ (by norm_num)]

/-! ## §6. The CONTROLLED ancilla width `cGcAnc` and the `WellTypedAt` tower.

  The controlled layout adds, above the uncontrolled `gcAnc = 3·bits+w+7`, the local control
  `cGcLocalCtrl = gcCtrl+1` and the full source register `srcA_idx cGcLocalCtrl [0..bits]`.  So the
  controlled ancilla width is `cGcAnc = 4·bits+w+9` (a `bits+2` increase), giving the total dimension
  `bits + cGcAnc = 5·bits+w+9` (the maximum touched index `srcA_idx cGcLocalCtrl bits` is one below). -/

/-! `cGcAnc` (controlled ancilla width `4·bits+w+9`) now lives in the dependency-free leaf module
    `FormalRV.Shor.GidneyControlledAncWidth` (same namespace) so lightweight consumers can name the width
    without pulling in the heavy controlled multiplier chain.  Re-exported here via that import. -/

/-- `ctrlMaskRead ctrl k` is a CCX cascade `CCX(ctrl, srcA_idx ctrl i, read_idx i)`; well-typed when
    the control, source, and read wires are in range and pairwise distinct. -/
theorem ctrlMaskRead_wellTyped (ctrl dim : Nat) (hctrl : ctrl < dim) :
    ∀ k, (∀ i, i < k → srcA_idx ctrl i < dim) → (∀ i, i < k → read_idx i < dim)
       → (∀ i, i < k → ctrl ≠ srcA_idx ctrl i) → (∀ i, i < k → ctrl ≠ read_idx i)
       → (∀ i, i < k → srcA_idx ctrl i ≠ read_idx i)
       → Gate.WellTyped dim (ctrlMaskRead ctrl k) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; show (0 : Nat) < dim; omega
  | succ k ih =>
      intro hs hr hcs hcr hsr
      show Gate.WellTyped dim (Gate.seq (ctrlMaskRead ctrl k)
        (Gate.CCX ctrl (srcA_idx ctrl k) (read_idx k)))
      exact ⟨ih (fun i hi => hs i (by omega)) (fun i hi => hr i (by omega))
          (fun i hi => hcs i (by omega)) (fun i hi => hcr i (by omega)) (fun i hi => hsr i (by omega)),
        hctrl, hs k (by omega), hr k (by omega), hcs k (by omega), hcr k (by omega), hsr k (by omega)⟩

/-- Well-typedness of the SOURCE-register controlled keystone (`ctrlMaskRead ; gidneyModAddRegMeasured`). -/
theorem cGidneyModAddRegMeasured_wellTypedAt (n p ctrl dim : Nat)
    (hctrl_lt : ctrl < dim) (hctrl_ge : adder_n_qubits (n + 2) + 1 ≤ ctrl)
    (hsrc : ∀ i, i < n + 2 → srcA_idx ctrl i < dim) (hdim : adder_n_qubits (n + 2) + 1 ≤ dim) :
    EGate.WellTypedAt dim (cGidneyModAddRegMeasured (n + 1) p ctrl) := by
  refine ⟨?_, ?_⟩
  · show Gate.WellTyped dim (ctrlMaskRead ctrl (n + 2))
    exact ctrlMaskRead_wellTyped ctrl dim hctrl_lt (n + 2) hsrc
      (fun i hi => by simp only [read_idx, adder_n_qubits] at hdim ⊢; omega)
      (fun i hi => by simp only [srcA_idx]; omega)
      (fun i hi => by simp only [read_idx, adder_n_qubits] at hctrl_ge ⊢; omega)
      (fun i hi => by simp only [srcA_idx, read_idx, adder_n_qubits] at hctrl_ge ⊢; omega)
  · exact gidneyModAddRegMeasured_wellTypedAt n p dim (by omega)

/-- **Well-typedness of the controlled window step** at the controlled dimension `5·(n+1)+w+9 ≤ dim`. -/
theorem cGcStep_wellTypedAt (w n a N numWin j dim : Nat)
    (hbw : numWin * w = n + 1) (hj : j < numWin) (hdim : 5 * (n + 1) + w + 9 ≤ dim) :
    EGate.WellTypedAt dim (cGcStep w (n + 1) a N numWin j) := by
  have hji : j * w + w ≤ numWin * w := by
    calc j * w + w = (j + 1) * w := by ring
    _ ≤ numWin * w := Nat.mul_le_mul_right w hj
  have hG1 : EGate.WellTypedAt dim
      (unaryQROMPos (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
        (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) ((n + 1) + 1)
        (biasedTableValue a N (n + 1) w j) w (gcCtrl w (n + 1) numWin) 0) := by
    apply unaryQROMPos_wellTypedAt (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
      (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) ((n + 1) + 1) (biasedTableValue a N (n + 1) w j) dim
      (by intro i i' h; simp only [gcCAnc] at h; omega) w (gcCtrl w (n + 1) numWin) 0
    · simp only [gcCtrl, gcYBase, adder_n_qubits]; omega
    · intro i hi; simp only [gcAIdxAt, gcYBase, adder_n_qubits]; omega
    · intro i hi; simp only [gcCAnc, gcYBase, adder_n_qubits]; omega
    · intro jj hjj; simp only [srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega
    · intro i i' hi _; simp only [gcAIdxAt, gcCAnc]; omega
    · intro i jj hi hjj; simp only [gcAIdxAt, srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega
    · intro i jj hi hjj; simp only [gcCAnc, srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega
    · intro i hi; simp only [gcCtrl, gcAIdxAt, gcYBase]; omega
    · intro i hi; simp only [gcCtrl, gcCAnc, gcYBase]; omega
    · intro jj hjj; simp only [gcCtrl, srcA_idx, cGcLocalCtrl, gcYBase]; omega
  refine ⟨⟨hG1, ?_⟩, hG1⟩
  apply cGidneyModAddRegMeasured_wellTypedAt n N (cGcLocalCtrl w (n + 1) numWin) dim
  · simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega
  · simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega
  · intro i hi; simp only [srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega
  · simp only [adder_n_qubits]; omega

theorem cGcMulN_wellTypedAt (w n a N numWin m dim : Nat)
    (hbw : numWin * w = n + 1) (hm : m ≤ numWin) (hdim : 5 * (n + 1) + w + 9 ≤ dim) :
    EGate.WellTypedAt dim (cGcMulN w (n + 1) a N numWin m) := by
  induction m with
  | zero => show Gate.WellTyped dim Gate.I; show (0 : Nat) < dim; omega
  | succ k ih =>
      have hsplit : cGcMulN w (n + 1) a N numWin (k + 1)
          = EGate.seq (cGcMulN w (n + 1) a N numWin k) (cGcStep w (n + 1) a N numWin k) := by
        unfold cGcMulN; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsplit]
      exact ⟨ih (by omega), cGcStep_wellTypedAt w n a N numWin k dim hbw (by omega) hdim⟩

theorem cGcMul_wellTypedAt (w n a N numWin dim : Nat)
    (hbw : numWin * w = n + 1) (hdim : 5 * (n + 1) + w + 9 ≤ dim) :
    EGate.WellTypedAt dim (cGcMul w (n + 1) a N numWin) :=
  cGcMulN_wellTypedAt w n a N numWin numWin dim hbw (le_refl _) hdim

theorem cGcSwap_wellTyped (w n numWin dim : Nat)
    (hbw : numWin * w = n + 1) (hdim : 5 * (n + 1) + w + 9 ≤ dim) :
    Gate.WellTyped dim (cGcSwap w (n + 1) numWin) := by
  apply cSwapCascade_wellTyped (cGcLocalCtrl w (n + 1) numWin) target_idx
    (fun k => gcYBase (n + 1) + k) dim (by simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega)
  intro i hi
  refine ⟨by simp only [target_idx]; omega,
          by simp only [gcYBase, adder_n_qubits]; omega,
          by simp only [target_idx, gcYBase, adder_n_qubits]; omega,
          by simp only [cGcLocalCtrl, gcCtrl, target_idx, gcYBase, adder_n_qubits]; omega,
          by simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits]; omega⟩

/-- **Well-typedness of the controlled in-place multiplier** on the same syntactic `EGate`. -/
theorem cGcMulInPlace_wellTypedAt (w n a ainv N numWin dim : Nat)
    (hbw : numWin * w = n + 1) (hdim : 5 * (n + 1) + w + 9 ≤ dim) :
    EGate.WellTypedAt dim (cGcMulInPlace w (n + 1) a ainv N numWin) :=
  ⟨⟨cGcMul_wellTypedAt w n a N numWin dim hbw hdim, cGcSwap_wellTyped w n numWin dim hbw hdim⟩,
   cGcMul_wellTypedAt w n (N - ainv) N numWin dim hbw hdim⟩

end FormalRV.Shor.GidneyControlledInPlace

-- ✅ the gadget swap transport (Fredkin infra is in ControlledSwap):
#verify_clean FormalRV.Shor.GidneyControlledInPlace.cGcSwap_transport_true
#verify_clean FormalRV.Shor.GidneyControlledInPlace.cGcSwap_false_id
-- ✅ the CONTROLLED IN-PLACE multiplier: control-true (a·x)%N / control-false invariant-preserved / count:
#verify_clean FormalRV.Shor.GidneyControlledInPlace.cGcMul_GCInv_from_acc
#verify_clean FormalRV.Shor.GidneyControlledInPlace.cGcMulInPlace_true
#verify_clean FormalRV.Shor.GidneyControlledInPlace.cGcMulInPlace_false
#verify_clean FormalRV.Shor.GidneyControlledInPlace.toffoli_cGcMulInPlace
-- ✅ the CONTROLLED-dimension WellTypedAt tower (dim = 5·(n+1)+w+9 = bits + cGcAnc):
#verify_clean FormalRV.Shor.GidneyControlledInPlace.cGidneyModAddRegMeasured_wellTypedAt
#verify_clean FormalRV.Shor.GidneyControlledInPlace.cGcStep_wellTypedAt
#verify_clean FormalRV.Shor.GidneyControlledInPlace.cGcMul_wellTypedAt
#verify_clean FormalRV.Shor.GidneyControlledInPlace.cGcSwap_wellTyped
#verify_clean FormalRV.Shor.GidneyControlledInPlace.cGcMulInPlace_wellTypedAt
