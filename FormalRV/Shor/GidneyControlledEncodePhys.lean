/-
  FormalRV.Shor.GidneyControlledEncodePhys — the PHYSICAL in-place controlled Gidney modular
  multiplier `cGcMulInPlacePhys` and its ENCODED corollaries — the composition bridge toward the
  routed stage / QPE weld.
  ════════════════════════════════════════════════════════════════════════════════════════════

  `cGcMulInPlacePhys` mirrors the exact `EGate` nesting of `cGcMulInPlace`
  (`cGcMul(a) ; cGcSwap ; cGcMul(N−ainv)`) `Com.useq`-for-`EGate.seq`, each out-of-place pass the
  FULLY CLOSED physical fold `cGcMulNPhys` of `GidneyControlledMulPhys` and the controlled (Fredkin)
  swap an embedded base gate.  `cGcMulEncodeGateControlledLocalPhys` wraps it in the (T-free, unitary)
  encode adapters `gcEncodeIn`/`gcEncodeOut`, mirroring `cGcMulEncodeGateControlledLocal`.

  HEADLINES:
   • `cGcMulInPlacePhys_outer_closed` — on two clean `CGCInv yₖ 0 cvalₖ` branches with a shared clean
     scratch band, the physical in-place multiplier transports `|f₁⟩⟨f₂|` to the exact Boolean
     post-state outer product of the syntactic `cGcMulInPlace` (3-stage compose; the pass-2 `CGCInv`
     derivations mined from `cGcMulInPlace_true/false`).
   • `cGcMulEncodeGateControlledLocalPhys_outer_on_encoded_cval` — on the CONTROLLED encoded basis
     states `cGcEncodedState x cval`, the physical encode gate realizes the exact syntactic
     `cGcMulEncodeGateControlledLocal`; scratch cleanliness is DERIVED from the encoded state
     (`encodeDataZeroAnc` is false out of band), NOT assumed.
   • `cGcMulEncodeGateControlledLocalPhys_outer_true_on_encoded` /
     `…_false_on_encoded` — the VALUE corollaries: control 1 ⟹ `x ↦ (a·x) mod N` on the encoding,
     control 0 ⟹ exact identity, both as outer-product equalities on `c_eval`.

  The encoded corollaries are the composition bridge toward the routed stage — NOT end-to-end: they
  start from encoded basis states; the routed/QPE weld is above this layer.  A Gidney-based semantic
  fill-in beyond QianXu/CainXu — NOT paper-resource-faithful.  COUNT GUARDRAIL: the physical circuit
  contains `flagComparePhaseU` per window per pass, whose comparator has genuine Toffoli content the
  counted `EGate` does NOT include — `EGate.toffoli` is NOT the physical count until a count bridge
  is proved (see `GidneyModAddRegPhys` §12).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyControlledMulPhys
import FormalRV.Shor.GidneyControlledEncode
import FormalRV.Verifier

namespace FormalRV.Shor.GidneyControlledEncodePhys

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyCheapModMulInPlace
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyControlledInPlace
open FormalRV.Shor.GidneyControlledEncode
open FormalRV.Shor.GidneyControlledMulPhys
open FormalRV.Shor.MeasuredStageCoherence
open Matrix

/-! ## §1. The physical defs — `cGcMulInPlace` / `cGcMulEncodeGateControlledLocal` mirrored
    `Com.useq`-for-`EGate.seq` (the nesting matches EXACTLY, so the `applyNat` composition on the
    right-hand sides is definitional). -/

/-- The physical in-place controlled multiplier: physical pass 1 (`cGcMulNPhys … a … numWin`), the
    embedded controlled (Fredkin) swap, physical pass 2 (`cGcMulNPhys … (N−ainv) … numWin`) — the
    exact `Com.useq` mirror of `cGcMulInPlace`'s `EGate.seq` nesting. -/
noncomputable def cGcMulInPlacePhys (dim w n a ainv N numWin S : Nat) : BaseCom dim :=
  Com.useq (Com.useq (cGcMulNPhys dim w n a N numWin S numWin)
      (Com.embedU (Gate.toUCom dim (cGcSwap w (n + 1) numWin))))
    (cGcMulNPhys dim w n (N - ainv) N numWin S numWin)

/-- The physical CONTROLLED encode gate: embedded `gcEncodeIn`, the physical in-place multiplier,
    embedded `gcEncodeOut` — the exact `Com.useq` mirror of `cGcMulEncodeGateControlledLocal`. -/
noncomputable def cGcMulEncodeGateControlledLocalPhys (dim w n a ainv N numWin S : Nat) :
    BaseCom dim :=
  Com.useq (Com.embedU (Gate.toUCom dim (gcEncodeIn w (n + 1) numWin)))
    (Com.useq (cGcMulInPlacePhys dim w n a ainv N numWin S)
      (Com.embedU (Gate.toUCom dim (gcEncodeOut w (n + 1) numWin))))

/-! ## §2. The encoded input is clean OUT OF BAND — every wire at or above `bits + cGcAnc` of
    `cGcEncodedState` is `false` (the single `update` sits at `cGcLocalCtrl < bits + cGcAnc`, and
    `encodeDataZeroAnc` is false out of band).  This is what lets the encoded corollaries DERIVE the
    scratch-cleanliness hypotheses instead of assuming them. -/

theorem cGcEncodedState_oob (w n numWin x cval q : Nat) (hbw : numWin * w = n + 1)
    (hq : (n + 1) + cGcAnc w (n + 1) ≤ q) :
    cGcEncodedState w (n + 1) numWin x cval q = false := by
  have hne : q ≠ cGcLocalCtrl w (n + 1) numWin := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits, cGcAnc, hbw] at hq ⊢
    omega
  simp only [cGcEncodedState]
  rw [update_neq _ _ _ _ hne]
  exact encodeDataZeroAnc_oob (by simp only [cGcAnc]; omega) hq

/-! ## §3. ★ THE PHYSICAL IN-PLACE HEADLINE ★ — 3-stage compose: physical pass 1
    (`cGcMulNPhys_outer_closed` at `m := numWin`, accumulators `0`), the embedded swap
    (`embedU_toUCom_outer`), physical pass 2 (per-branch `CGCInv` mined from
    `cGcMulInPlace_true/false`'s proofs: control OFF ⟹ swap is a literal identity, control ON ⟹
    `cGcSwap_transport_true` exchanges the folded accumulator and the y-register). -/

theorem cGcMulInPlacePhys_outer_closed (dim w n a ainv N numWin S : Nat)
    (y₁ cval₁ y₂ cval₂ : Nat) (f₁ f₂ : Nat → Bool)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hdim0 : 0 < dim) (hN : 0 < N)
    (hNW : N ≤ 2 ^ (n + 1)) (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hy₁ : y₁ < N) (hy₂ : y₂ < N)
    (hcv₁ : cval₁ = 0 ∨ cval₁ = 1) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    (hg₁ : CGCInv w (n + 1) numWin y₁ 0 cval₁ f₁) (hg₂ : CGCInv w (n + 1) numWin y₂ 0 cval₂ f₂)
    (hSpos : (n + 1) + cGcAnc w (n + 1) ≤ S) (hSdim : S + 2 * (n + 3) + 2 ≤ dim)
    (hSclean₁ : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → f₁ q = false)
    (hSclean₂ : ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → f₂ q = false) :
    c_eval (cGcMulInPlacePhys dim w n a ainv N numWin S) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcMulInPlace w (n + 1) a ainv N numWin) f₁)
        * (f_to_vec dim (EGate.applyNat (cGcMulInPlace w (n + 1) a ainv N numWin) f₂))ᴴ := by
  have hdim59 : 5 * (n + 1) + w + 9 ≤ dim := by
    simp only [cGcAnc] at hSpos; omega
  -- per-branch post-swap CGCInv (mined from `cGcMulInPlace_true/false`)
  have key : ∀ (y cval : Nat) (f : Nat → Bool), y < N → (cval = 0 ∨ cval = 1) →
      CGCInv w (n + 1) numWin y 0 cval f →
      ∃ Y A, A < N ∧ CGCInv w (n + 1) numWin Y A cval
        (Gate.applyNat (cGcSwap w (n + 1) numWin)
          (EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) f)) := by
    intro y cval f hy hcv hg
    have hfold := cGcInv_fold w n a N numWin y 0 cval hw hN hNW hbw hN hcv f hg numWin (le_refl _)
    rcases hcv with h0 | h1
    · subst h0
      rw [if_neg (by omega)] at hfold
      have hlc : EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) f
          (cGcLocalCtrl w (n + 1) numWin) = false := by
        obtain ⟨_, hlc, _⟩ := hfold
        simpa using hlc
      refine ⟨y, 0, hN, ?_⟩
      rw [cGcSwap_false_id w n numWin hbw _ hlc]
      exact hfold
    · subst h1
      rw [if_pos rfl] at hfold
      have hA'N : WindowedArith.windowedLookupFold a N w (WindowedArith.window w y) numWin 0 < N :=
        windowedLookupFold_lt a N w _ 0 hN hN numWin
      exact ⟨_, y, hy,
        cGcSwap_transport_true w n numWin y _ hbw (lt_of_lt_of_le hy hNW)
          (lt_of_lt_of_le hA'N hNW) _ hfold⟩
  -- the shared scratch band stays clean through pass 1 and the swap (frames above the footprint)
  have hclean_s : ∀ (f : Nat → Bool), (∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 → f q = false) →
      ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 →
        Gate.applyNat (cGcSwap w (n + 1) numWin)
          (EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) f) q = false := by
    intro f hcl q hq hq'
    have hqth : (n + 1) + cGcAnc w (n + 1) ≤ q := le_trans hSpos hq
    have h1 : Gate.applyNat (cGcSwap w (n + 1) numWin)
        (EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) f) q
        = EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) f q :=
      cGcSwap_frame w n numWin hbw _ q hqth
    rw [h1, cGcMulN_frame w n a N numWin hbw f q hqth numWin]
    exact hcl q hq hq'
  obtain ⟨Y₁, A₁, hA₁, hinv₁⟩ := key y₁ cval₁ f₁ hy₁ hcv₁ hg₁
  obtain ⟨Y₂, A₂, hA₂, hinv₂⟩ := key y₂ cval₂ f₂ hy₂ hcv₂ hg₂
  -- 3-stage compose
  simp only [cGcMulInPlacePhys, c_eval_useq]
  rw [cGcMulNPhys_outer_closed dim w n a N numWin S numWin y₁ 0 cval₁ y₂ 0 cval₂ f₁ f₂
        hw (le_refl numWin) hbw hdim0 hN hNW hdim hN hN hcv₁ hcv₂ hg₁ hg₂ hSpos hSdim
        hSclean₁ hSclean₂,
      embedU_toUCom_outer dim (cGcSwap w (n + 1) numWin)
        (cGcSwap_wellTyped w n numWin dim hbw hdim59)
        (EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) f₁)
        (EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) f₂),
      cGcMulNPhys_outer_closed dim w n (N - ainv) N numWin S numWin Y₁ A₁ cval₁ Y₂ A₂ cval₂
        (Gate.applyNat (cGcSwap w (n + 1) numWin)
          (EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) f₁))
        (Gate.applyNat (cGcSwap w (n + 1) numWin)
          (EGate.applyNat (cGcMulN w (n + 1) a N numWin numWin) f₂))
        hw (le_refl numWin) hbw hdim0 hN hNW hdim hA₁ hA₂ hcv₁ hcv₂ hinv₁ hinv₂ hSpos hSdim
        (hclean_s f₁ hSclean₁) (hclean_s f₂ hSclean₂)]
  rfl

/-! ## §4. ★★ THE ENCODED COROLLARIES ★★ — the routed-QPE composition bridge.  On encoded basis
    states the scratch-cleanliness hypotheses are DERIVED (`cGcEncodedState_oob` + the encode-in
    frame), NOT assumed. -/

theorem cGcMulEncodeGateControlledLocalPhys_outer_on_encoded_cval
    (dim w n a ainv N numWin S : Nat) (x₁ cval₁ x₂ cval₂ : Nat)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hdim0 : 0 < dim) (hN : 0 < N)
    (hNW : N ≤ 2 ^ (n + 1)) (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hx₁ : x₁ < N) (hx₂ : x₂ < N)
    (hcv₁ : cval₁ = 0 ∨ cval₁ = 1) (hcv₂ : cval₂ = 0 ∨ cval₂ = 1)
    (hSpos : (n + 1) + cGcAnc w (n + 1) ≤ S) (hSdim : S + 2 * (n + 3) + 2 ≤ dim) :
    c_eval (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)
        (f_to_vec dim (cGcEncodedState w (n + 1) numWin x₁ cval₁)
          * (f_to_vec dim (cGcEncodedState w (n + 1) numWin x₂ cval₂))ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
            (cGcEncodedState w (n + 1) numWin x₁ cval₁))
        * (f_to_vec dim (EGate.applyNat (cGcMulEncodeGateControlledLocal w (n + 1) a ainv N numWin)
            (cGcEncodedState w (n + 1) numWin x₂ cval₂)))ᴴ := by
  have hdim59 : 5 * (n + 1) + w + 9 ≤ dim := by
    simp only [cGcAnc] at hSpos; omega
  have hwtIn : Gate.WellTyped dim (gcEncodeIn w (n + 1) numWin) :=
    gcEncodeIn_wellTyped w n numWin dim hbw (by omega)
  have hwtOut : Gate.WellTyped dim (gcEncodeOut w (n + 1) numWin) :=
    gcEncodeOut_wellTyped w n numWin dim hbw (by omega)
  -- the encode-in bridge: encoded input → clean CGCInv internal state, per branch
  have hcg₁ : CGCInv w (n + 1) numWin x₁ 0 cval₁
      (Gate.applyNat (gcEncodeIn w (n + 1) numWin) (cGcEncodedState w (n + 1) numWin x₁ cval₁)) :=
    cGcEncodeIn_CGCInv w n a numWin x₁ cval₁ hbw (lt_of_lt_of_le hx₁ hNW)
  have hcg₂ : CGCInv w (n + 1) numWin x₂ 0 cval₂
      (Gate.applyNat (gcEncodeIn w (n + 1) numWin) (cGcEncodedState w (n + 1) numWin x₂ cval₂)) :=
    cGcEncodeIn_CGCInv w n a numWin x₂ cval₂ hbw (lt_of_lt_of_le hx₂ hNW)
  -- scratch cleanliness DERIVED: encode-in frames the band, and the encoding is clean out of band
  have hscr : ∀ (x cval : Nat), ∀ q, S ≤ q → q < S + 2 * (n + 3) + 2 →
      Gate.applyNat (gcEncodeIn w (n + 1) numWin) (cGcEncodedState w (n + 1) numWin x cval) q
        = false := by
    intro x cval q hq _
    have hqc : (n + 1) + cGcAnc w (n + 1) ≤ q := le_trans hSpos hq
    have hfr : Gate.applyNat (gcEncodeIn w (n + 1) numWin)
        (cGcEncodedState w (n + 1) numWin x cval) q
        = cGcEncodedState w (n + 1) numWin x cval q :=
      gcEncodeIn_frame w n numWin hbw _ q
        (by simp only [gcAnc]; simp only [cGcAnc] at hqc; omega)
    rw [hfr]
    exact cGcEncodedState_oob w n numWin x cval q hbw hqc
  -- 3-stage compose (encode-in ; in-place ; encode-out)
  simp only [cGcMulEncodeGateControlledLocalPhys, c_eval_useq]
  rw [embedU_toUCom_outer dim (gcEncodeIn w (n + 1) numWin) hwtIn
        (cGcEncodedState w (n + 1) numWin x₁ cval₁) (cGcEncodedState w (n + 1) numWin x₂ cval₂),
      cGcMulInPlacePhys_outer_closed dim w n a ainv N numWin S x₁ cval₁ x₂ cval₂
        (Gate.applyNat (gcEncodeIn w (n + 1) numWin) (cGcEncodedState w (n + 1) numWin x₁ cval₁))
        (Gate.applyNat (gcEncodeIn w (n + 1) numWin) (cGcEncodedState w (n + 1) numWin x₂ cval₂))
        hw hbw hdim0 hN hNW hdim hx₁ hx₂ hcv₁ hcv₂ hcg₁ hcg₂ hSpos hSdim
        (hscr x₁ cval₁) (hscr x₂ cval₂),
      embedU_toUCom_outer dim (gcEncodeOut w (n + 1) numWin) hwtOut
        (EGate.applyNat (cGcMulInPlace w (n + 1) a ainv N numWin)
          (Gate.applyNat (gcEncodeIn w (n + 1) numWin) (cGcEncodedState w (n + 1) numWin x₁ cval₁)))
        (EGate.applyNat (cGcMulInPlace w (n + 1) a ainv N numWin)
          (Gate.applyNat (gcEncodeIn w (n + 1) numWin)
            (cGcEncodedState w (n + 1) numWin x₂ cval₂)))]
  rfl

/-! ## §5. The VALUE corollaries — the cval theorem's right-hand side rewritten with the existing
    FULL-function value equalities `cGcMulEncodeGateControlledLocal_apply_true/false`. -/

/-- **★ CONTROL-TRUE PHYSICAL ENCODED VALUE ★** — on the encoded basis states with the local control
    preset to 1, the PHYSICAL encode gate computes `x ↦ (a·x) mod N` on the encoding, as an
    outer-product equality on `c_eval`. -/
theorem cGcMulEncodeGateControlledLocalPhys_outer_true_on_encoded
    (dim w n a ainv N numWin S : Nat) (x₁ x₂ : Nat)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hdim0 : 0 < dim) (hN : 0 < N)
    (hNW : N ≤ 2 ^ (n + 1)) (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hx₁ : x₁ < N) (hx₂ : x₂ < N) (hainv : ainv < N) (h_inv : a * ainv % N = 1)
    (hSpos : (n + 1) + cGcAnc w (n + 1) ≤ S) (hSdim : S + 2 * (n + 3) + 2 ≤ dim) :
    c_eval (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)
        (f_to_vec dim (cGcEncodedState w (n + 1) numWin x₁ 1)
          * (f_to_vec dim (cGcEncodedState w (n + 1) numWin x₂ 1))ᴴ)
      = f_to_vec dim (cGcEncodedState w (n + 1) numWin ((a * x₁) % N) 1)
        * (f_to_vec dim (cGcEncodedState w (n + 1) numWin ((a * x₂) % N) 1))ᴴ := by
  rw [cGcMulEncodeGateControlledLocalPhys_outer_on_encoded_cval dim w n a ainv N numWin S x₁ 1 x₂ 1
        hw hbw hdim0 hN hNW hdim hx₁ hx₂ (Or.inr rfl) (Or.inr rfl) hSpos hSdim,
      cGcMulEncodeGateControlledLocal_apply_true w n a ainv N numWin x₁ hw hN hNW hbw hx₁ hainv h_inv,
      cGcMulEncodeGateControlledLocal_apply_true w n a ainv N numWin x₂ hw hN hNW hbw hx₂ hainv h_inv]

/-- **★ CONTROL-FALSE PHYSICAL ENCODED IDENTITY ★** — with the local control preset to 0, the
    PHYSICAL encode gate is the exact identity on the encoded outer product. -/
theorem cGcMulEncodeGateControlledLocalPhys_outer_false_on_encoded
    (dim w n a ainv N numWin S : Nat) (x₁ x₂ : Nat)
    (hw : 0 < w) (hbw : numWin * w = n + 1) (hdim0 : 0 < dim) (hN : 0 < N)
    (hNW : N ≤ 2 ^ (n + 1)) (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (hx₁ : x₁ < N) (hx₂ : x₂ < N)
    (hSpos : (n + 1) + cGcAnc w (n + 1) ≤ S) (hSdim : S + 2 * (n + 3) + 2 ≤ dim) :
    c_eval (cGcMulEncodeGateControlledLocalPhys dim w n a ainv N numWin S)
        (f_to_vec dim (cGcEncodedState w (n + 1) numWin x₁ 0)
          * (f_to_vec dim (cGcEncodedState w (n + 1) numWin x₂ 0))ᴴ)
      = f_to_vec dim (cGcEncodedState w (n + 1) numWin x₁ 0)
        * (f_to_vec dim (cGcEncodedState w (n + 1) numWin x₂ 0))ᴴ := by
  rw [cGcMulEncodeGateControlledLocalPhys_outer_on_encoded_cval dim w n a ainv N numWin S x₁ 0 x₂ 0
        hw hbw hdim0 hN hNW hdim hx₁ hx₂ (Or.inl rfl) (Or.inl rfl) hSpos hSdim,
      cGcMulEncodeGateControlledLocal_apply_false w n a ainv N numWin x₁ hw hN hNW hbw hx₁,
      cGcMulEncodeGateControlledLocal_apply_false w n a ainv N numWin x₂ hw hN hNW hbw hx₂]

end FormalRV.Shor.GidneyControlledEncodePhys

-- ✅ the encoded input is clean out of band (derives the scratch hypotheses in the corollaries):
#verify_clean FormalRV.Shor.GidneyControlledEncodePhys.cGcEncodedState_oob
-- ✅ ★ THE PHYSICAL IN-PLACE HEADLINE: the physical `cGcMul(a) ; cGcSwap ; cGcMul(N−ainv)` realizes
--    the exact syntactic `cGcMulInPlace` on off-diagonal outer products of clean CGCInv branches:
#verify_clean FormalRV.Shor.GidneyControlledEncodePhys.cGcMulInPlacePhys_outer_closed
-- ✅ ★★ THE ENCODED COMPOSITION BRIDGE (scratch cleanliness DERIVED from the encoded state):
#verify_clean FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys_outer_on_encoded_cval
-- ✅ ★★ the VALUE corollaries: control 1 ⟹ x ↦ (a·x) mod N on the encoding / control 0 ⟹ identity:
#verify_clean FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys_outer_true_on_encoded
#verify_clean FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys_outer_false_on_encoded
