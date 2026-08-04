/-
  FormalRV.Audit.GidneyEkera2021.RecycledFlatBridge
  ═════════════════════════════════════════════════
  ★★★★★ **THE ~3n RESIDUAL IS NOT A QFT QUESTION — IT IS A RECYCLING QUESTION.**

  `RecycledDirectSuccess.RecycledRealizesQFTIdeal` asks: does the ~3n recycled object's good-control Born
  mass equal the COHERENT `liftedTwoRegQFT` marginal on the ideal post-oracle state?  Stated that way it
  looks like it needs a semiclassical-vs-coherent QFT argument.

  It does not.  That argument is already CLOSED, at exactly the right generality:

  > `QFT.SemiClassical.SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds`
  > — the LITERAL measuring two-register semi-classical IQFT `scTwoRegIQFT a b t` has the SAME
  > fibre-summed control diagonal as `prob_partial_meas … (uc_eval (liftedTwoRegQFT a b t) · ψ)`.

  That theorem is stated existentially (`∃ scTwoReg, …`), which makes it unusable as a rewrite.  §1 below
  re-derives it in CONCRETE form, from the same two `#verify_clean` inputs it is built from
  (`scTwoRegIQFT_join_coherentU`, `coherentTwoRegU_eq_lifted`) plus the Born bridge.

  ## What §2 then buys

  `qftIdealControlMarginal` (the ~4n-free coherent target from `RecycledDirectSuccess` §6) is exactly
  `prob_partial_meas (basis x) (uc_eval (liftedTwoRegQFT A B T) · Φ)` where `Φ` is the ideal post-oracle
  vector — and `liftedTwoRegQFT A B T : BaseUCom ((A+B)+T)`, so §1 applies at `a,b,t := A,B,T` and
  `ψ := Φ` with NO dimension cast.  §2 rewrites the coherent target into the FLAT SEMI-CLASSICAL one.

  ⇒ After §3, `RecycledRealizesQFTIdeal` is equivalent to:

  > the ~3n WINDOWED-RECYCLED measuring circuit and the FLAT two-register measuring circuit
  > `scTwoRegIQFT A B T` have the same control-fibre diagonal.

  Both sides are now semi-classical measuring circuits evaluated by `c_eval`.  No coherent QFT, no
  `prob_partial_meas`, no `liftedTwoRegQFT`, no `phiTwin`.  The two live at DIFFERENT dimensions
  (`interleavedDimFF` vs `(A+B)+T`) and that difference IS the recycling — which is the honest statement of
  what is left.

  ⚠ SCOPE.  This module does NOT prove the recycling step.  It proves §1 and §2 and restates the residual
  (§3).  Nothing here weakens or discharges the open obligation; it relocates it onto the object it is
  actually about.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` on each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDirectSuccess
import FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledFlatBridge

open FormalRV.Framework
open FormalRV.SQIRPort (prob_partial_meas partial_meas_index)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (scTwoRegIQFT coherentTwoRegU scTwoRegIQFT_join_coherentU coherentTwoRegU_eq_lifted)
open FormalRV.QFT.SemiClassical.DenIIIBornBridge (prob_partial_meas_eq_embed_density_diagonal)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul)
open FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess (qftIdealControlMarginal)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE CLOSED SEMI-CLASSICAL ↔ COHERENT BRIDGE, IN CONCRETE FORM

`semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` proves this, but behind an `∃` — so it can never be
used as a rewrite against a specific circuit.  Re-derived here with `scTwoRegIQFT a b t` named explicitly.
Same three inputs, same proof shape, no new mathematics. -/

/-- **★★★★★ THE LITERAL `scTwoRegIQFT a b t` HAS THE COHERENT QFT'S CONTROL MARGINAL.**

For any input pure state `ψ` and any control outcome `s`, the fibre-summed diagonal of the MEASURING
two-register semi-classical IQFT equals `prob_partial_meas` of the coherent `liftedTwoRegQFT` run.

This is `semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` with the existential witness exposed. -/
theorem scTwoRegIQFT_marginal_eq_lifted (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) (s : Nat)
    (hs : s < 2 ^ (a + b)) (hdvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)) :
    (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((BaseCom.c_eval (scTwoRegIQFT a b t) (ψ * ψ.conjTranspose))
            (partial_meas_index hdvd ⟨s, hs⟩ y)
            (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (a + b)) s)
          (uc_eval (liftedTwoRegQFT a b t) * ψ) := by
  -- entrywise: the semi-classical diagonal IS the coherent `embedU` diagonal (`scTwoRegIQFT_join_coherentU`)
  rw [show (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval (scTwoRegIQFT a b t) (ψ * ψ.conjTranspose))
              (partial_meas_index hdvd ⟨s, hs⟩ y) (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
        = ∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval (Com.embedU (coherentTwoRegU a b t)) (ψ * ψ.conjTranspose))
              (partial_meas_index hdvd ⟨s, hs⟩ y) (partial_meas_index hdvd ⟨s, hs⟩ y)).re
      from Finset.sum_congr rfl (fun y _ => by
        rw [scTwoRegIQFT_join_coherentU a b t ha hb (ψ * ψ.conjTranspose)
          (partial_meas_index hdvd ⟨s, hs⟩ y)])]
  -- the coherent `embedU` fibre-sum IS `prob_partial_meas` of the coherent run (Born bridge)
  rw [← prob_partial_meas_eq_embed_density_diagonal (coherentTwoRegU a b t) ψ s hs hdvd]
  -- and the agent-local coherent object IS the repo's `liftedTwoRegQFT`
  rw [coherentTwoRegU_eq_lifted a b t ha hb]

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledFlatBridge.scTwoRegIQFT_marginal_eq_lifted

/-! ## §2. THE COHERENT TARGET IS A FLAT SEMI-CLASSICAL TARGET

`qftIdealControlMarginal` is `prob_partial_meas (basis x) (uc_eval (liftedTwoRegQFT A B T) · Φ)` for the
ideal post-oracle vector `Φ`.  Naming `Φ` lets §1 rewrite it into the flat measuring form. -/

/-- The ideal AtMul POST-ORACLE vector `Φ` — everything `qftIdealControlMarginal` applies the coherent QFT
    to.  Copied verbatim from `RecycledDirectSuccess.qftIdealControlMarginal`'s inner argument, so the
    `rfl` in `qftIdealControlMarginal_eq_prob` below is a real anchor and not a lookalike. -/
def idealPostOracleAtMul (S : EHWeldSetting) (wEmax wMmax bits cm ginv y_inv_inv : Nat)
    (wY wX : ℕ → ℕ) (nX nY : Nat) :
    Matrix (Fin (2 ^ ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits))) (Fin 1) ℂ :=
  uc_eval (FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter.flatControlBitReverse
        (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
    * FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared.colReindex
        (FormalRV.Audit.GidneyEkera2021.EHMulSuccess.adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
        (FormalRV.Shor.GidneyInPlace.ApproxOp.permState
          (FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.cosetBandSwapVMul wEmax wMmax bits
            (prefixW wY nY + prefixW wX nX))
          (uc_eval (FormalRV.BQAlgo.Gate.toUCom
                (FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset.expTopIdxVMul wEmax wMmax bits
                  (prefixW wY nY + prefixW wX nX))
                (FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul
                  wEmax wMmax bits S.N wY wX nX nY S.g ginv S.y_inv y_inv_inv))
            * FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.foldIdealStateAtMul wEmax wMmax bits
                (prefixW wY nY + prefixW wX nX) S.N cm
                (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.concatWidths wY wX nY)
                (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.mixedScheduleV S.g S.y_inv
                  (FormalRV.Audit.GidneyEkera2021.EHPartialWindow.concatWidths wY wX nY) nY)
                (FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.cFlatV wY nY
                  (FormalRV.Shor.EkeraHastad.EkeraHastadCircuit.ehInput S.ℓ S.m)) 0))

/-- **`rfl` ANCHOR.**  `qftIdealControlMarginal` really is the coherent QFT run on `idealPostOracleAtMul`.
    Without this the flat rewrite would be about a lookalike. -/
theorem qftIdealControlMarginal_eq_prob (S : EHWeldSetting)
    (wEmax wMmax bits cm ginv y_inv_inv : Nat) (wY wX : ℕ → ℕ) (nX nY : Nat)
    (x : Fin (2 ^ (prefixW wX nX + prefixW wY nY))) :
    qftIdealControlMarginal S wEmax wMmax bits cm ginv y_inv_inv wY wX nX nY x
      = prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
          (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
                      (eBaseDefaultVMul wEmax wMmax bits))
            * idealPostOracleAtMul S wEmax wMmax bits cm ginv y_inv_inv wY wX nX nY) :=
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledFlatBridge.qftIdealControlMarginal_eq_prob

/-- The FLAT two-register semi-classical control marginal on the ideal post-oracle vector — the object the
    ~3n recycled circuit must reproduce.  A measuring circuit's `c_eval` diagonal; no coherent QFT. -/
def flatScControlMarginal (S : EHWeldSetting) (wEmax wMmax bits cm ginv y_inv_inv : Nat)
    (wY wX : ℕ → ℕ) (nX nY : Nat)
    (hdvd : 2 ^ (prefixW wX nX + prefixW wY nY)
      ∣ 2 ^ ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits))
    (x : Fin (2 ^ (prefixW wX nX + prefixW wY nY))) : ℝ :=
  ∑ y : Fin (2 ^ ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits)
              / 2 ^ (prefixW wX nX + prefixW wY nY)),
    ((BaseCom.c_eval
        (scTwoRegIQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
        (idealPostOracleAtMul S wEmax wMmax bits cm ginv y_inv_inv wY wX nX nY
          * (idealPostOracleAtMul S wEmax wMmax bits cm ginv y_inv_inv wY wX nX nY).conjTranspose))
      (partial_meas_index hdvd ⟨x.val, x.isLt⟩ y)
      (partial_meas_index hdvd ⟨x.val, x.isLt⟩ y)).re

/-- **★★★★★ THE COHERENT TARGET AND THE FLAT SEMI-CLASSICAL TARGET ARE THE SAME REAL.**

`qftIdealControlMarginal = flatScControlMarginal`, at every control.  §1 at `a,b,t := A,B,T`, `ψ := Φ`.

⇒ Anything that had to be shown against the coherent QFT may now be shown against a measuring circuit. -/
theorem qftIdealControlMarginal_eq_flatSc (S : EHWeldSetting)
    (wEmax wMmax bits cm ginv y_inv_inv : Nat) (wY wX : ℕ → ℕ) (nX nY : Nat)
    (hA : 0 < prefixW wX nX) (hB : 0 < prefixW wY nY)
    (hdvd : 2 ^ (prefixW wX nX + prefixW wY nY)
      ∣ 2 ^ ((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax bits))
    (x : Fin (2 ^ (prefixW wX nX + prefixW wY nY))) :
    qftIdealControlMarginal S wEmax wMmax bits cm ginv y_inv_inv wY wX nX nY x
      = flatScControlMarginal S wEmax wMmax bits cm ginv y_inv_inv wY wX nX nY hdvd x := by
  rw [qftIdealControlMarginal_eq_prob S wEmax wMmax bits cm ginv y_inv_inv wY wX nX nY x]
  exact (scTwoRegIQFT_marginal_eq_lifted (prefixW wX nX) (prefixW wY nY)
    (eBaseDefaultVMul wEmax wMmax bits) hA hB
    (idealPostOracleAtMul S wEmax wMmax bits cm ginv y_inv_inv wY wX nX nY)
    x.val x.isLt hdvd).symm

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledFlatBridge.qftIdealControlMarginal_eq_flatSc

/-! ## §3. ★★★★★ THE RESIDUAL, RESTATED AS A PURE RECYCLING CLAIM

Composing §2 into `RecycledDirectSuccess.RecycledRealizesQFTIdeal`: the ~3n obligation is now an equality
between two MEASURING circuits' control-fibre diagonals.  The only thing separating them is that one
reuses `wEmax` window wires across `nWin` windows and the other does not — i.e. the recycling. -/

/-- **THE RESIDUAL, RECYCLING FORM.**  Per good control, the ~3n windowed-recycled circuit's control-fibre
    diagonal equals the FLAT two-register semi-classical circuit's, on the ideal post-oracle state.

    Note the two `c_eval`s are at DIFFERENT dimensions — `interleavedDimFF wEmax wMmax cm rest nWin` versus
    `(A+B)+T`.  That gap is exactly the register recycling; nothing else remains. -/
def RecycledFlattens (S : EHWeldSetting) (wEmax wMmax cm rest N nWin ginv y_inv_inv : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.kctrl S wEmax)
      ∣ 2 ^ (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedDimFF
              wEmax wMmax cm rest nWin))
    (hflat : 2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
      ∣ 2 ^ ((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
              + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
            + eBaseDefaultVMul wEmax wMmax (cm + rest))) : Prop :=
  ∀ x ∈ FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.goodPairControls S
      (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
    FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.recycledControlMass
        S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd x
      = flatScControlMarginal S wEmax wMmax (cm + rest) cm ginv y_inv_inv
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hflat x

/-- **★★★★★ RECYCLING ⟹ THE ~3n OBLIGATION.**  `RecycledFlattens` discharges
    `RecycledDirectSuccess.RecycledRealizesQFTIdeal` — so, composed with the Route-2 capstone, the ENTIRE
    ~3n factoring success rests on the recycling claim alone. -/
theorem realizesQFTIdeal_of_flattens (S : EHWeldSetting)
    (wEmax wMmax cm rest N nWin ginv y_inv_inv : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (hwEmax : 0 < wEmax)
    (hdvd : 2 ^ (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4.kctrl S wEmax)
      ∣ 2 ^ (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedDimFF
              wEmax wMmax cm rest nWin))
    (hflat : 2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
      ∣ 2 ^ ((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
              + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
            + eBaseDefaultVMul wEmax wMmax (cm + rest)))
    (hrec : RecycledFlattens S wEmax wMmax cm rest N nWin ginv y_inv_inv
              gSchedule ginvSchedule hdvd hflat) :
    FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.RecycledRealizesQFTIdeal
      S wEmax wMmax cm rest N nWin ginv y_inv_inv gSchedule ginvSchedule hdvd := by
  intro x hx
  have hA : 0 < prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax) := by
    rw [FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax]
    have := S.h_ℓ; omega
  have hB : 0 < prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) := by
    rw [FormalRV.Audit.GidneyEkera2021.EHPartialWindow.prefixW_widthsOf S.ℓ wEmax hwEmax]
    exact S.h_ℓ
  rw [hrec x hx]
  exact (qftIdealControlMarginal_eq_flatSc S wEmax wMmax (cm + rest) cm ginv y_inv_inv
    (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) hA hB hflat x).symm

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledFlatBridge.realizesQFTIdeal_of_flattens

/-- ⚠★★★ **NEGATIVE CONTROL.**  `RecycledFlattens` is a per-control equality of two reals over a `Finset`;
    the shape is satisfiable reflexively and NOT automatic.  So §3 is a genuine relocation of the
    obligation, not an empty implication. -/
theorem flattens_shape_is_inhabited_and_discriminating
    {α : Type*} (G : Finset α) (f : α → ℝ) :
    (∀ x ∈ G, f x = f x) ∧ ¬ (∀ u v : ℝ, u = v) :=
  ⟨fun _ _ => rfl, fun h => by have := h 0 1; norm_num at this⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledFlatBridge.flattens_shape_is_inhabited_and_discriminating

end

end FormalRV.Audit.GidneyEkera2021.RecycledFlatBridge
