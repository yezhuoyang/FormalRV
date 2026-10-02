import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.QppmBindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableContract

/-!
Stage adapters consume the canonical QPPM contracts through their single shared
binding owner. Definition agreement and guard extraction are checked against the
actual parsed file; the computational phase law is not supplied independently.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.GidneyEkera2021.HoareQppmStageContracts

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTableContract
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking

/-- The canonical resource-extended file retains the actual phase-table definitions. -/
theorem phase_definitions_agree : DefAgreeOn geDefs QppmBindings.defs phaseDefinitions := by
  intro nm hn
  simp only [phaseDefinitions, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The full unlookup row's final requires clause is the bounded phase-table guard. -/
theorem unlookup_phase_guard (F : Nat) (c : Ctx)
    (h : SProp'.holds QppmBindings.defs F c QppmBindings.ge2021Unlookup.spec.requires) :
    SProp'.holds QppmBindings.defs F c phaseGuard := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hphase⟩ := h
  exact hphase

/-- The lookup-add row binds the same guard rather than assuming a separate parity law. -/
theorem lookupAdd_phase_guard (F : Nat) (c : Ctx)
    (h : SProp'.holds QppmBindings.defs F c QppmBindings.gLaRunwayAt.spec.requires) :
    SProp'.holds QppmBindings.defs F c phaseGuard := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hphase⟩ := h
  exact hphase

/-- Single-piece geometry is an explicit parsed requirement of the supported row. -/
theorem lookupAdd_single_piece (F : Nat) (c : Ctx) (bits gSep pieceLen : Nat)
    (hb : c.lookupVar "bits" = (bits : ℂ))
    (hg : c.lookupVar "gSep" = (gSep : ℂ))
    (hp : c.lookupVar "pieceLen" = (pieceLen : ℂ))
    (h : SProp'.holds QppmBindings.defs F c QppmBindings.gLaRunwayAt.spec.requires) :
    gSep = bits ∧ pieceLen = bits := by
  obtain ⟨hg', hp', _⟩ := h
  simp only [SProp'.holds, CmpOp.rel] at hg' hp'
  rw [valN_var _ F _ _ _ hg, valN_var _ F _ _ _ hb, toI_cast, toI_cast] at hg'
  rw [valN_var _ F _ _ _ hp, valN_var _ F _ _ _ hb, toI_cast, toI_cast] at hp'
  exact ⟨by exact_mod_cast hg', by exact_mod_cast hp'⟩

/-- The actual unlookup precondition determines every packed phase-table entry. -/
theorem unlookup_table_of_requires (F : Nat) (c : Ctx)
    (w W tOff : Nat) (T Tbar : Nat → Nat)
    (hw : c.lookupVar "w" = (w : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (ht : c.lookupVar "tOff" = (tOff : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (hTbar : ∀ a, c.lookupArr "Tbar" a = (Tbar a : ℂ))
    (h : SProp'.holds QppmBindings.defs (F + 4) c
      QppmBindings.ge2021Unlookup.spec.requires) :
    ∀ i, i < W → ∀ lo, lo < 2 ^ (w / 2) →
      Tbar (tOff * (W * 2 ^ (w / 2)) + i * 2 ^ (w / 2) + lo) =
        phaseWordN (w / 2) (w - w / 2) (fun a => bitN (T (tOff + a)) i) lo :=
  phaseGuard_values QppmBindings.defs phase_definitions_agree F c w W tOff T Tbar
    hw hW ht hT hTbar (unlookup_phase_guard (F + 4) c h)

/-- The actual lookup-add precondition supplies the same table law to its unlookup call. -/
theorem lookupAdd_table_of_requires (F : Nat) (c : Ctx)
    (w W tOff : Nat) (T Tbar : Nat → Nat)
    (hw : c.lookupVar "w" = (w : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (ht : c.lookupVar "tOff" = (tOff : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (hTbar : ∀ a, c.lookupArr "Tbar" a = (Tbar a : ℂ))
    (h : SProp'.holds QppmBindings.defs (F + 4) c
      QppmBindings.gLaRunwayAt.spec.requires) :
    ∀ i, i < W → ∀ lo, lo < 2 ^ (w / 2) →
      Tbar (tOff * (W * 2 ^ (w / 2)) + i * 2 ^ (w / 2) + lo) =
        phaseWordN (w / 2) (w - w / 2) (fun a => bitN (T (tOff + a)) i) lo :=
  phaseGuard_values QppmBindings.defs phase_definitions_agree F c w W tOff T Tbar
    hw hW ht hT hTbar (lookupAdd_phase_guard (F + 4) c h)

private def phaseupOffset : SExpr :=
  .add (.add (.mul (.var "tOff") (.mul (.var "W") (.pow (.lit 2) (.var "kL"))))
    (.mul (.var "i") (.pow (.lit 2) (.var "kL")))) (.var "lo")

/-- The standalone phaseup row also supplies its table through the same source
definition. Its explicitly parsed half-width equations determine the split. -/
theorem phaseup_table_of_requires (F : Nat) (c : Ctx)
    (kL kH W tOff : Nat) (T Tbar : Nat → Nat)
    (hkL : c.lookupVar "kL" = (kL : ℂ))
    (hkH : c.lookupVar "kH" = (kH : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (ht : c.lookupVar "tOff" = (tOff : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ))
    (hTbar : ∀ a, c.lookupArr "Tbar" a = (Tbar a : ℂ))
    (h : SProp'.holds QppmBindings.defs (F + 4) c
      QppmBindings.ge2021UnlookPhaseup.spec.requires) :
    ∀ i, i < W → ∀ lo, lo < 2 ^ kL →
      Tbar (tOff * (W * 2 ^ kL) + i * 2 ^ kL + lo) =
        phaseWordN kL kH (fun a => bitN (T (tOff + a)) i) lo := by
  obtain ⟨_, _, _, hsplitL, hsplitH, _, _, _, _, _, _, _, _, hguard⟩ := h
  have heval := evalF_defEnv_congr geDefs QppmBindings.defs phaseDefinitions
    phase_definitions_agree phaseDefinitions_closed
  have hsum (n : Nat) : SExpr.evalF geDefs n c (.add (.var "kL") (.var "kH")) =
      ((kL + kH : Nat) : ℂ) := valN_add _ _ _ _ _ kL kH
        (valN_var _ _ _ _ _ hkL) (valN_var _ _ _ _ _ hkH)
  have hcallL : CallsWithin phaseDefinitions (.app "halfLo" [.add (.var "kL") (.var "kH")]) := by
    simp [CallsWithin, SExpr.appsOf, phaseDefinitions]
  have hcallH : CallsWithin phaseDefinitions (.app "halfHi" [.add (.var "kL") (.var "kH")]) := by
    simp [CallsWithin, SExpr.appsOf, phaseDefinitions]
  have hvalueL : SExpr.evalF geDefs (F + 4) c
      (.app "halfLo" [.add (.var "kL") (.var "kH")]) =
        (((kL + kH) / 2 : Nat) : ℂ) :=
    ResourceProof.halfLo_value (F + 3) c _ _ (hsum (F + 3))
  have hvalueH : SExpr.evalF geDefs (F + 4) c
      (.app "halfHi" [.add (.var "kL") (.var "kH")]) =
        (((kL + kH) - (kL + kH) / 2 : Nat) : ℂ) :=
    ResourceProof.halfHi_value (F + 3) c _ _ (hsum (F + 3))
  simp only [SProp'.holds, CmpOp.rel] at hsplitL hsplitH
  rw [valN_var _ _ _ _ _ hkL, ← heval (F + 4) _ hcallL c,
    hvalueL, toI_cast, toI_cast] at hsplitL
  rw [valN_var _ _ _ _ _ hkH, ← heval (F + 4) _ hcallH c,
    hvalueH, toI_cast, toI_cast] at hsplitH
  have hsL : kL = (kL + kH) / 2 := by exact_mod_cast hsplitL
  have hsH : kH = (kL + kH) - (kL + kH) / 2 := by exact_mod_cast hsplitH
  intro i hi lo hlo
  have hi' : i < toN (SExpr.evalF QppmBindings.defs (F + 4) c (.var "W")) := by
    rw [valN_toN (valN_var _ _ _ _ _ hW)]
    exact hi
  have hg := hguard i hi'
  let ci := c.withVar "i" (i : ℂ)
  have hkLi : ci.lookupVar "kL" = (kL : ℂ) := by
    simpa [ci, Ctx.withVar, Ctx.lookupVar] using hkL
  have hlo' : lo < toN (SExpr.evalF QppmBindings.defs (F + 4) ci
      (.pow (.lit 2) (.var "kL"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hkLi))]
    exact hlo
  have hentry := hg lo hlo'
  let cil := ci.withVar "lo" (lo : ℂ)
  have hKLi : cil.lookupVar "kL" = (kL : ℂ) := by
    simpa [cil, ci, Ctx.withVar, Ctx.lookupVar] using hkL
  have hKHi : cil.lookupVar "kH" = (kH : ℂ) := by
    simpa [cil, ci, Ctx.withVar, Ctx.lookupVar] using hkH
  have hWi : cil.lookupVar "W" = (W : ℂ) := by
    simpa [cil, ci, Ctx.withVar, Ctx.lookupVar] using hW
  have hti : cil.lookupVar "tOff" = (tOff : ℂ) := by
    simpa [cil, ci, Ctx.withVar, Ctx.lookupVar] using ht
  have hii : cil.lookupVar "i" = (i : ℂ) := by simp [cil, ci, Ctx.withVar, Ctx.lookupVar]
  have hli : cil.lookupVar "lo" = (lo : ℂ) := by simp [cil, Ctx.withVar, Ctx.lookupVar]
  have hp : SExpr.evalF QppmBindings.defs (F + 4) cil (.pow (.lit 2) (.var "kL")) =
      ((2 ^ kL : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hKLi)
  have hword := word_eq_of_contract_equality QppmBindings.defs phase_definitions_agree F cil
    phaseupOffset (.add (.var "kL") (.var "kH")) (.var "tOff") (.var "i") (.var "lo")
    (tOff * (W * 2 ^ kL) + i * 2 ^ kL + lo) (kL + kH) tOff i lo T Tbar
    (by simp [CallsWithin, phaseupOffset, SExpr.appsOf])
    (by simp [CallsWithin, SExpr.appsOf]) (by simp [CallsWithin, SExpr.appsOf])
    (by simp [CallsWithin, SExpr.appsOf]) (by simp [CallsWithin, SExpr.appsOf])
    (by
      unfold phaseupOffset
      exact valN_add _ _ _ _ _ _ lo
        (valN_add _ _ _ _ _ _ _
          (valN_mul _ _ _ _ _ tOff _ (valN_var _ _ _ _ _ hti)
            (valN_mul _ _ _ _ _ W _ (valN_var _ _ _ _ _ hWi) hp))
          (valN_mul _ _ _ _ _ i _ (valN_var _ _ _ _ _ hii) hp))
        (valN_var _ _ _ _ _ hli))
    (valN_add _ _ _ _ _ kL kH (valN_var _ _ _ _ _ hKLi) (valN_var _ _ _ _ _ hKHi))
    (valN_var _ _ _ _ _ hti) (valN_var _ _ _ _ _ hii) (valN_var _ _ _ _ _ hli)
    (fun a _ => hT (tOff + a)) (hTbar _) hentry
  rw [← hsH, ← hsL] at hword
  exact hword

#verify_clean phase_definitions_agree
#verify_clean unlookup_phase_guard
#verify_clean lookupAdd_phase_guard
#verify_clean lookupAdd_single_piece
#verify_clean unlookup_table_of_requires
#verify_clean lookupAdd_table_of_requires
#verify_clean phaseup_table_of_requires

end FormalRV.Audit.GidneyEkera2021.HoareQppmStageContracts
