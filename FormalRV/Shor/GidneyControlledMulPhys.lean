/-
  FormalRV.Shor.GidneyControlledMulPhys — the RESIDUAL-FREE PHYSICAL FOLD of the controlled
  windowed multiplier: `cGcMulNPhys`/`cGcMulPhys` mirror the exact `EGate` fold `cGcMulN`/`cGcMul`
  step-for-step, each window realized by the FULLY CLOSED physical step of
  `GidneyModAddRegPhys.cGcStepPhys_outer_closed` (both Babbush lookups, both measured-adder carry
  sweeps, the read-word `mzList` clear AND the final flag `mz` all discharged concretely — the flag
  via the concrete comparator-phase fixup `flagComparePhaseU`).

  HEADLINES `cGcMulNPhys_outer_closed` / `cGcMulPhys_outer_closed`: on two branches `f₁`/`f₂` in
  clean `CGCInv` shape (fully INDEPENDENT window addresses `yₖ`, accumulators `accₖ < N`, local
  control values `cvalₖ`) with a shared clean scratch band `[S, S + 2(n+3) + 2)` above the fold
  footprint, the physical fold transports the off-diagonal outer product `|f₁⟩⟨f₂|` to the EXACT
  Boolean post-state outer product of the syntactic `cGcMulN`/`cGcMul`.

  A Gidney-based semantic fill-in beyond QianXu/CainXu — NOT paper-resource-faithful.  COUNT
  GUARDRAIL: the physical fold now CONTAINS `flagComparePhaseU` per window, whose comparator has
  genuine Toffoli content the counted `EGate` (`toffoli_cGcStep`, where `EGate.mz` is cost-0) does
  NOT include — the old `EGate.toffoli` count is NOT the physical count until a count bridge is
  proved (see `GidneyModAddRegPhys` §12).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyModAddRegPhys
import FormalRV.Shor.GidneyControlledEncode
import FormalRV.Verifier

namespace FormalRV.Shor.GidneyControlledMulPhys

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.MeasuredStageCoherence
open FormalRV.Shor.GidneyModAddRegPhys
open FormalRV.Shor.MeasuredPhaseFnUncompute (measPhaseFnUncompute)
open FormalRV.Shor.FlagComparePhase (flagComparePhaseU)
open FormalRV.Shor.GidneyControlledInPlace (cGcAnc)
open FormalRV.Shor.GidneyControlledEncode (cGcStep_frame cGcMulN_frame)
open Matrix

/-! ## §1. Public split/zero lemmas for the `EGate` fold (the in-file `cGcMulN_succ` is private). -/

/-- `cGcMulN` splits off its last window (public restatement of the private `cGcMulN_succ`). -/
theorem cGcMulN_split (w bits a N numWin m : Nat) :
    cGcMulN w bits a N numWin (m + 1)
      = EGate.seq (cGcMulN w bits a N numWin m) (cGcStep w bits a N numWin m) := by
  unfold cGcMulN
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `cGcMulN … 0` is the Boolean identity. -/
theorem cGcMulN_zero_applyNat (w bits a N numWin : Nat) (g : Nat → Bool) :
    EGate.applyNat (cGcMulN w bits a N numWin 0) g = g := by
  simp [cGcMulN, EGate.applyNat, Gate.applyNat_I]

/-- The per-step-reduced lookup fold stays below the modulus (each step ends in `% N`). -/
theorem windowedLookupFold_lt (a N w : Nat) (v : Nat → Nat) (acc : Nat)
    (hN : 0 < N) (hacc : acc < N) (m : Nat) :
    WindowedArith.windowedLookupFold a N w v m acc < N := by
  cases m with
  | zero => exact hacc
  | succ k => exact Nat.mod_lt _ hN

/-! ## §2. Adapter: `CGCInv` yields exactly the per-branch register bundle of
    `cGcStepPhys_outer_closed` (block encoded, flag clear, root on, local control at `cval`,
    source word clean, Babbush AND-ancillas clean).  Pure destructuring:
    `gcFlag (n+1) = adder_n_qubits (n+2)` and the `(n+1)+1 = n+2` widths are definitional. -/

theorem cgcInv_to_stepPhys_hyps (w n numWin y acc cval : Nat) (f : Nat → Bool)
    (hg : CGCInv w (n + 1) numWin y acc cval f) :
    (∀ k, k < adder_n_qubits (n + 2) → f k = adder_input_F (n + 2) 0 acc k)
    ∧ f (adder_n_qubits (n + 2)) = false
    ∧ f (gcCtrl w (n + 1) numWin) = true
    ∧ f (cGcLocalCtrl w (n + 1) numWin) = decide (cval = 1)
    ∧ (∀ i, i < n + 2 → f (srcA_idx (cGcLocalCtrl w (n + 1) numWin) i) = false)
    ∧ (∀ i, i < w → f (gcCAnc w (n + 1) numWin i) = false) := by
  obtain ⟨⟨hblock, hflag, _hy, hanc, hctrl⟩, hlocal, hsrc⟩ := hg
  exact ⟨hblock, hflag, hctrl, hlocal, hsrc, hanc⟩

/-! ## §3. The physical fold — `cGcMulN`'s `foldl` mirrored `Com.useq`-for-`EGate.seq`, each
    window the CLOSED physical step (comparator-phase flag fixup at scratch base `S`), the
    `EGate.base Gate.I` init mirrored by the embedded identity.  Indices baked in at width
    `bits := n + 1` — VERBATIM the instantiation in `cGcStepPhys_outer_closed`'s conclusion. -/

/-- The first `m` windows of the physical controlled multiplier. -/
noncomputable def cGcMulNPhys (dim w n a N numWin S : Nat) : Nat → BaseCom dim
  | 0 => Com.embedU (Gate.toUCom dim Gate.I)
  | m + 1 =>
      Com.useq (cGcMulNPhys dim w n a N numWin S m)
        (cGcStepPhysFlagOnly dim w (n + 1) a N numWin m
          (measPhaseFnUncompute dim
            (flagComparePhaseU dim (n + 2) (2 ^ (n + 2) - N) (cGcLocalCtrl w (n + 1) numWin)
              (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
            (adder_n_qubits (n + 2))))

/-- The whole physical controlled windowed mod-N multiply-add gadget — physical `cGcMul`. -/
noncomputable def cGcMulPhys (dim w n a N numWin S : Nat) : BaseCom dim :=
  cGcMulNPhys dim w n a N numWin S numWin

/-! ## §4. THE FOLD HEADLINE — the physical fold transports off-diagonal outer products to the
    exact Boolean post-states of the syntactic `cGcMulN`, all per-branch data independent. -/

theorem cGcMulNPhys_outer_closed (dim w n a N numWin S : Nat)
    (m : Nat) (y₁ acc₁ cval₁ y₂ acc₂ cval₂ : Nat) (f₁ f₂ : Nat → Bool)
    (hw : 0 < w) (hm : m ≤ numWin) (hbw : numWin * w = n + 1)
    (hdim0 : 0 < dim) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hacc₁ : acc₁ < N) (hacc₂ : acc₂ < N)
    (hcv₁ : cval₁ = 0 ∨ cval₁ = 1) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    (hg₁ : CGCInv w (n + 1) numWin y₁ acc₁ cval₁ f₁)
    (hg₂ : CGCInv w (n + 1) numWin y₂ acc₂ cval₂ f₂)
    (hSpos : (n + 1) + cGcAnc w (n + 1) ≤ S) (hSdim : S + 2 * (n + 3) + 2 ≤ dim)
    (hSclean₁ : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → f₁ q = false)
    (hSclean₂ : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → f₂ q = false) :
    c_eval (cGcMulNPhys dim w n a N numWin S m) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) f₁)
        * (f_to_vec dim (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) f₂))ᴴ := by
  induction m with
  | zero =>
      simp only [cGcMulNPhys, cGcMulN_zero_applyNat]
      rw [embedU_toUCom_outer dim Gate.I (show Gate.WellTyped dim Gate.I from hdim0) f₁ f₂,
          Gate.applyNat_I, Gate.applyNat_I]
  | succ m ih =>
      have hm' : m ≤ numWin := by omega
      have hj : m < numWin := by omega
      -- the m-fold branch invariants (per-branch accumulator recursions)
      have hfold₁ := cGcInv_fold w n a N numWin y₁ acc₁ cval₁ hw hN hNW hbw hacc₁ hcv₁ f₁ hg₁ m hm'
      have hfold₂ := cGcInv_fold w n a N numWin y₂ acc₂ cval₂ hw hN hNW hbw hacc₂ hcv₂ f₂ hg₂ m hm'
      -- the register bundle at the m-fold states
      obtain ⟨hblk₁, hflag₁, hroot₁, hctrlv₁, hsrc₁, hcanc₁⟩ :=
        cgcInv_to_stepPhys_hyps w n numWin y₁ _ cval₁ _ hfold₁
      obtain ⟨hblk₂, hflag₂, hroot₂, hctrlv₂, hsrc₂, hcanc₂⟩ :=
        cgcInv_to_stepPhys_hyps w n numWin y₂ _ cval₂ _ hfold₂
      -- the m-fold accumulators stay in-spec
      have haccN₁ : (if cval₁ = 1 then WindowedArith.windowedLookupFold a N w
          (WindowedArith.window w y₁) m acc₁ else acc₁) < N := by
        split_ifs
        · exact windowedLookupFold_lt a N w _ acc₁ hN hacc₁ m
        · exact hacc₁
      have haccN₂ : (if cval₂ = 1 then WindowedArith.windowedLookupFold a N w
          (WindowedArith.window w y₂) m acc₂ else acc₂) < N := by
        split_ifs
        · exact windowedLookupFold_lt a N w _ acc₂ hN hacc₂ m
        · exact hacc₂
      have hpow : (2 : Nat) ^ (n + 1) ≤ 2 ^ (n + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hx₁ := lt_of_lt_of_le haccN₁ (le_trans hNW hpow)
      have hx₂ := lt_of_lt_of_le haccN₂ (le_trans hNW hpow)
      -- the step's scratch threshold: srcA-top ≤ fold footprint ≤ S
      have hSpos' : srcA_idx (cGcLocalCtrl w (n + 1) numWin) (n + 2) ≤ S := by
        have h : srcA_idx (cGcLocalCtrl w (n + 1) numWin) (n + 2)
            ≤ (n + 1) + cGcAnc w (n + 1) := by
          simp only [srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits, cGcAnc]
          omega
        omega
      -- the scratch band stays clean across the m-fold (frame above the footprint)
      have hSclean₁' : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 →
          EGate.applyNat (cGcMulN w (n + 1) a N numWin m) f₁ q = false := by
        intro q hq hq'
        rw [cGcMulN_frame w n a N numWin hbw f₁ q (by omega) m]
        exact hSclean₁ q hq hq'
      have hSclean₂' : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 →
          EGate.applyNat (cGcMulN w (n + 1) a N numWin m) f₂ q = false := by
        intro q hq hq'
        rw [cGcMulN_frame w n a N numWin hbw f₂ q (by omega) m]
        exact hSclean₂ q hq hq'
      -- peel the last window on both sides
      have hsplit₁ : EGate.applyNat (cGcMulN w (n + 1) a N numWin (m + 1)) f₁
          = EGate.applyNat (cGcStep w (n + 1) a N numWin m)
              (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) f₁) := by
        rw [cGcMulN_split]; rfl
      have hsplit₂ : EGate.applyNat (cGcMulN w (n + 1) a N numWin (m + 1)) f₂
          = EGate.applyNat (cGcStep w (n + 1) a N numWin m)
              (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) f₂) := by
        rw [cGcMulN_split]; rfl
      simp only [cGcMulNPhys, c_eval_useq]
      rw [ih hm', hsplit₁, hsplit₂]
      -- the closed physical step at window m on the m-fold branch states
      exact cGcStepPhys_outer_closed dim w n a N numWin m
        (if cval₁ = 1 then WindowedArith.windowedLookupFold a N w
          (WindowedArith.window w y₁) m acc₁ else acc₁) cval₁
        (if cval₂ = 1 then WindowedArith.windowedLookupFold a N w
          (WindowedArith.window w y₂) m acc₂ else acc₂) cval₂ S
        (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) f₁)
        (EGate.applyNat (cGcMulN w (n + 1) a N numWin m) f₂)
        hw hj hdim0 hN hdim hNW haccN₁ haccN₂ hx₁ hx₂ hcv₁ hcv₂
        hblk₁ hblk₂ hflag₁ hflag₂ hroot₁ hroot₂ hctrlv₁ hctrlv₂ hsrc₁ hsrc₂ hcanc₁ hcanc₂
        hSpos' hSdim hSclean₁' hSclean₂'

/-- **★ THE WHOLE-MULTIPLIER HEADLINE ★** — `cGcMulNPhys_outer_closed` at `m := numWin`:
    the residual-free physical fold realizes the EXACT syntactic `cGcMul` on off-diagonal
    outer products of clean `CGCInv` branches. -/
theorem cGcMulPhys_outer_closed (dim w n a N numWin S : Nat)
    (y₁ acc₁ cval₁ y₂ acc₂ cval₂ : Nat) (f₁ f₂ : Nat → Bool)
    (hw : 0 < w) (hbw : numWin * w = n + 1)
    (hdim0 : 0 < dim) (hN : 0 < N) (hNW : N ≤ 2 ^ (n + 1))
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hacc₁ : acc₁ < N) (hacc₂ : acc₂ < N)
    (hcv₁ : cval₁ = 0 ∨ cval₁ = 1) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    (hg₁ : CGCInv w (n + 1) numWin y₁ acc₁ cval₁ f₁)
    (hg₂ : CGCInv w (n + 1) numWin y₂ acc₂ cval₂ f₂)
    (hSpos : (n + 1) + cGcAnc w (n + 1) ≤ S) (hSdim : S + 2 * (n + 3) + 2 ≤ dim)
    (hSclean₁ : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → f₁ q = false)
    (hSclean₂ : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → f₂ q = false) :
    c_eval (cGcMulPhys dim w n a N numWin S) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcMul w (n + 1) a N numWin) f₁)
        * (f_to_vec dim (EGate.applyNat (cGcMul w (n + 1) a N numWin) f₂))ᴴ :=
  cGcMulNPhys_outer_closed dim w n a N numWin S numWin y₁ acc₁ cval₁ y₂ acc₂ cval₂ f₁ f₂
    hw (le_refl numWin) hbw hdim0 hN hNW hdim hacc₁ hacc₂ hcv₁ hcv₂ hg₁ hg₂
    hSpos hSdim hSclean₁ hSclean₂

end FormalRV.Shor.GidneyControlledMulPhys

-- ✅ public split / zero-fold / fold-bound helpers:
#verify_clean FormalRV.Shor.GidneyControlledMulPhys.cGcMulN_split
#verify_clean FormalRV.Shor.GidneyControlledMulPhys.cGcMulN_zero_applyNat
#verify_clean FormalRV.Shor.GidneyControlledMulPhys.windowedLookupFold_lt
-- ✅ the adapter: `CGCInv` destructures into exactly the per-branch register bundle of
--    `cGcStepPhys_outer_closed`:
#verify_clean FormalRV.Shor.GidneyControlledMulPhys.cgcInv_to_stepPhys_hyps
-- ✅ ★ THE FOLD HEADLINE: the residual-free physical fold realizes the exact `cGcMulN` on
--    off-diagonal outer products (per-window closed physical step; accumulators via cGcInv_fold;
--    scratch band framed across the fold):
#verify_clean FormalRV.Shor.GidneyControlledMulPhys.cGcMulNPhys_outer_closed
-- ✅ ★ THE WHOLE-MULTIPLIER HEADLINE at m := numWin (the exact `cGcMul` syntactic object):
#verify_clean FormalRV.Shor.GidneyControlledMulPhys.cGcMulPhys_outer_closed
