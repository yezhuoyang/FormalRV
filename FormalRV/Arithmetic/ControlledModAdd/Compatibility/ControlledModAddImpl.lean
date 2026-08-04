/-
  FormalRV.Arithmetic.ControlledModAdd.Compatibility.ControlledModAddImpl
  ───────────────────────────────────────────────────────────────────────
  THE COMPATIBILITY FILE — reconstructs the LEGACY bundled object
  `VerifiedShor.ControlledModAdd.ControlledModAddImpl` from the separate
  certificates, so that every existing Shor theorem stays untouched.

  This is the strangler seam.  Nothing above it changes:
  `VerifiedShor.correct`, `VerifiedShor.ControlledModAdd.sqirCuccaroImpl`, the
  six projection aliases (`clean_wellTyped`, `clean_targetDecode`, …) and the
  multiplier proof chain are all left exactly as they were.  What this file
  adds is a SECOND route to the same object:

      six independently-proved certificates  ⟶  the one bundled `clean` field

  and the machine-checked statement that the reconstructed object is
  *definitionally the legacy one* (`legacyImplFromCertificates_eq`), not a
  look-alike.

  Direction of dependence: Compatibility → certificates → Contracts → Spec.
  Nothing in the certificate layer knows this file exists.
-/
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Certified
import FormalRV.Shor.VerifiedShor.MultiplierStepLayerIntro

namespace FormalRV.Arithmetic.ControlledModAdd

open FormalRV.BQAlgo
open FormalRV.Arithmetic.ControlledModAdd.Cuccaro

/-- Field-wise transport of a contract `Layout` into the legacy
`VerifiedShor.ControlledModAdd.ControlledModAddLayout` record.  The two records
have the same eight fields; this makes the correspondence explicit and
checkable rather than implicit. -/
def Layout.toLegacy (L : Layout) : VerifiedShor.ControlledModAdd.ControlledModAddLayout where
  ancillaWidth := L.ancillaWidth
  flagPos := L.flagPos
  topCarryPos := L.topCarryPos
  workspaceUpperBound := L.workspaceUpperBound
  inputEncode := L.inputEncode
  targetDecode := L.targetDecode
  readDecode := L.readDecode
  controlAllowed := L.controlAllowed

/-- The transported Cuccaro layout IS the legacy SQIR/Cuccaro layout. -/
theorem toLegacy_cuccaroLayout :
    Layout.toLegacy cuccaroLayout
      = VerifiedShor.ControlledModAdd.sqirCuccaroLayout := rfl

/-- **THE RECONSTRUCTION.**  The legacy six-conjunct `ControlledModAddImpl`,
rebuilt from the four separately-provable certificates:

| legacy conjunct | discharged by | proved in |
|---|---|---|
| 1 `Gate.WellTyped` | `LayoutSafe.wellTyped` | `Cuccaro/Layout.lean` (via `Cuccaro/WellTyped.lean`) |
| 2 target decode | `FunctionalCorrect` | `Cuccaro/Functional.lean` |
| 3 read register `= 0` | `ReturnsZero` (register role) | `Cuccaro/Ancilla.lean` |
| 4 top carry `= false` | `ReturnsZero` (wire role) | `Cuccaro/Ancilla.lean` |
| 5 flag `= false` | `ReturnsZero` (wire role) | `Cuccaro/Ancilla.lean` |
| 6 control preserved | `RestoresBorrowed` | `Cuccaro/Ancilla.lean` |

No conjunct is proved here; each is *cited*. -/
noncomputable def legacyImplFromCertificates :
    VerifiedShor.ControlledModAdd.ControlledModAddImpl where
  layout := Layout.toLegacy cuccaroLayout
  gate := cuccaroImpl.gate
  clean := by
    intro bits N c x controlIdx control hbits hN_pos hN hN2 hc hx
      hcontrol_allowed hcontrol_ne_flag h_control_workspace_lt
    have hvalid : Spec.Valid ⟨bits, N, c⟩ := by
      refine ⟨hbits, hN_pos, hN, hN2, hc⟩
    have hcs : CallSite cuccaroImpl ⟨bits, N, c⟩ x controlIdx := by
      refine ⟨hvalid, hx, ?_, ?_, ?_⟩
      · exact hcontrol_allowed
      · exact hcontrol_ne_flag
      · exact h_control_workspace_lt
    obtain ⟨hzWires, hzRegs⟩ :=
      cuccaro_returnsZero ⟨bits, N, c⟩ x controlIdx control hcs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. typing, from the LAYOUT certificate (no semantics involved)
      exact (cuccaro_layoutSafe ⟨bits, N, c⟩).wellTyped controlIdx
        hcontrol_allowed hcontrol_ne_flag h_control_workspace_lt
    · -- 2. functional
      exact cuccaro_functionalCorrect ⟨bits, N, c⟩ x controlIdx control hcs
    · -- 3. read register returns 0
      exact hzRegs _ (by simp [cuccaroRoles, Layout.toLegacy, cuccaroLayout])
    · -- 4. top carry returns false
      exact hzWires _ (by simp [cuccaroRoles, Layout.toLegacy, cuccaroLayout])
    · -- 5. flag returns false
      exact hzWires _ (by simp [cuccaroRoles, Layout.toLegacy, cuccaroLayout])
    · -- 6. borrowed control wire restored
      have h := cuccaro_restoresBorrowed ⟨bits, N, c⟩ x controlIdx control hcs
        controlIdx (by simp [cuccaroRoles])
      simpa [Impl.inState] using h

/-- **THE LEGACY OBJECT IS UNCHANGED.**  The certificate-assembled instance is
*definitionally* `VerifiedShor.ControlledModAdd.sqirCuccaroImpl` — same layout,
same gate, and the `clean` field is a `Prop` (proof irrelevance).  So every
existing consumer of `sqirCuccaroImpl` is literally consuming this object; no
downstream proof term changes. -/
theorem legacyImplFromCertificates_eq :
    legacyImplFromCertificates = VerifiedShor.ControlledModAdd.sqirCuccaroImpl := rfl

/-- The legacy `gate` field is the SQIR/Cuccaro controlled modular adder — the
gate the verified modular multiplier and hence `VerifiedShor.correct` run. -/
theorem legacyImplFromCertificates_gate (bits N c controlIdx : Nat) :
    legacyImplFromCertificates.gate bits N c controlIdx
      = sqir_style_controlledModAddConst_gate bits 2 N c controlIdx 1 := rfl

/-! ## The legacy projection aliases still work verbatim

Smoke checks: the six `VerifiedShor.ControlledModAdd.clean_*` aliases applied to
the reconstructed object.  These are the exact call shapes the multiplier proof
chain uses, so if the reconstruction were subtly different they would not
elaborate. -/

theorem legacy_clean_targetDecode_roundtrip
    (bits N c x controlIdx : Nat) (control : Bool)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hc : c < N) (hx : x < N)
    (hcontrol_allowed : controlIdx < 2 ∨ 2 + 2 * bits + 1 ≤ controlIdx)
    (hcontrol_ne_flag : controlIdx ≠ 1)
    (h_control_workspace_lt : controlIdx < sqir_modmult_rev_anc bits) :
    cuccaro_target_val bits 2
        (FormalRV.BQAlgo.Gate.applyNat
          (legacyImplFromCertificates.gate bits N c controlIdx)
          (FormalRV.Framework.update (cuccaro_input_F 2 false 0 x) controlIdx control))
      = (if control then (x + c) % N else x) :=
  VerifiedShor.ControlledModAdd.clean_targetDecode legacyImplFromCertificates
    bits N c x controlIdx control hbits hN_pos hN hN2 hc hx
    hcontrol_allowed hcontrol_ne_flag h_control_workspace_lt

theorem legacy_clean_wellTyped_roundtrip
    (bits N c x controlIdx : Nat) (control : Bool)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hc : c < N) (hx : x < N)
    (hcontrol_allowed : controlIdx < 2 ∨ 2 + 2 * bits + 1 ≤ controlIdx)
    (hcontrol_ne_flag : controlIdx ≠ 1)
    (h_control_workspace_lt : controlIdx < sqir_modmult_rev_anc bits) :
    FormalRV.BQAlgo.Gate.WellTyped (sqir_modmult_rev_anc bits)
      (legacyImplFromCertificates.gate bits N c controlIdx) :=
  VerifiedShor.ControlledModAdd.clean_wellTyped legacyImplFromCertificates
    bits N c x controlIdx control hbits hN_pos hN hN2 hc hx
    hcontrol_allowed hcontrol_ne_flag h_control_workspace_lt

#verify_clean FormalRV.Arithmetic.ControlledModAdd.legacyImplFromCertificates_eq
#verify_clean FormalRV.Arithmetic.ControlledModAdd.legacy_clean_targetDecode_roundtrip
#verify_clean FormalRV.Arithmetic.ControlledModAdd.legacy_clean_wellTyped_roundtrip

end FormalRV.Arithmetic.ControlledModAdd
