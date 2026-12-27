import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.QParamSpec.Congr.DefEnvHoldsCongr
import FormalRV.QParamSpec.QParam.QParamCtxCongr
import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParam.Elab

/-!
# Transport of a parsed row between sources with the same gadgets

This module transports a parsed spec row between two sources that declare the same gadget bodies, spec
text and `define`s. `instantiate_genv_congr` is the gadget-table half, for gadget tables that agree
(`GenvAgree`) on the names a circuit calls (`callNames`), `block_defEnv_congr` is the `define`-table
half, and `parsedCall_transport` combines them.
-/

set_option autoImplicit false
namespace CxGenvCongr

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-- the gadget a call node resolves to -/
def resolved (n : String) : String := if isRev n then dropRev n else n

/-- the gadgets a circuit calls directly -/
def callNames : Circ → List String
  | .call n _ _ => [resolved n]
  | .cif _ b => callNames b
  | .cifPar _ _ _ _ b => callNames b
  | .ctrl _ b => callNames b
  | .embed _ b => callNames b
  | .forRange _ _ _ b => callNames b
  | .forRangeH _ _ _ b => callNames b
  | .forRangeDown _ _ b => callNames b
  | .ite _ a b => callNames a ++ callNames b
  | .seq a b => callNames a ++ callNames b
  | _ => []

theorem callNames_substE (σ : List (String × GExpr)) :
    ∀ c : Circ, callNames (c.substE σ) = callNames c := by
  intro c
  induction c generalizing σ with
  | cif _ b ih => exact ih _
  | cifPar _ _ _ _ b ih => exact ih _
  | ctrl _ b ih => exact ih _
  | embed _ b ih => exact ih _
  | forRange _ _ _ b ih => exact ih _
  | forRangeH _ _ _ b ih => exact ih _
  | forRangeDown _ _ b ih => exact ih _
  | ite _ a b iha ihb => simp only [Circ.substE, callNames, iha, ihb]
  | seq a b iha ihb => simp only [Circ.substE, callNames, iha, ihb]
  | _ => rfl

theorem callNames_place : ∀ (c : Circ) (m : MapExpr) (c' : Circ), Circ.place m c = some c' →
    callNames c' = callNames c := by
  intro c
  induction c with
  | skip => intro m c' h; simp only [Circ.place, Option.some.injEq] at h; subst h; rfl
  | X q => intro m c' h; simp only [Circ.place, Option.map_eq_some_iff] at h
           obtain ⟨_, _, rfl⟩ := h; rfl
  | H q => intro m c' h; simp only [Circ.place, Option.map_eq_some_iff] at h
           obtain ⟨_, _, rfl⟩ := h; rfl
  | Rz q k => intro m c' h; simp only [Circ.place, Option.map_eq_some_iff] at h
              obtain ⟨_, _, rfl⟩ := h; rfl
  | measure q k => intro m c' h; simp only [Circ.place, Option.map_eq_some_iff] at h
                   obtain ⟨_, _, rfl⟩ := h; rfl
  | CX a b =>
    intro m c' h
    simp only [Circ.place] at h
    split at h <;> simp_all
    subst h; rfl
  | CCX a b d =>
    intro m c' h
    simp only [Circ.place] at h
    split at h <;> simp_all
    subst h; rfl
  | prim n args => intro m c' h; simp [Circ.place] at h
  | call n args p =>
    intro m c' h
    simp only [Circ.place, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; rfl
  | cif q b ih =>
    intro m c' h
    simp only [Circ.place, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    exact ih m b' hb
  | cifPar v n q0 p0 b ih =>
    intro m c' h
    simp only [Circ.place, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    exact ih m b' hb
  | ctrl q b ih =>
    intro m c' h
    simp only [Circ.place] at h
    split at h
    · rename_i b' _ hb
      simp only [Option.some.injEq] at h; subst h
      exact ih m b' hb
    · simp at h
  | embed o b ih =>
    intro m c' h
    simp only [Circ.place] at h
    split at h
    · rename_i m' _; exact ih m' c' h
    · simp at h
  | ite p a b iha ihb =>
    intro m c' h
    simp only [Circ.place] at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h; subst h
      simp only [callNames, iha m a' ha, ihb m b' hb]
    · simp at h
  | seq a b iha ihb =>
    intro m c' h
    simp only [Circ.place] at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h; subst h
      simp only [callNames, iha m a' ha, ihb m b' hb]
    · simp at h
  | forRange v lo hi b ih =>
    intro m c' h
    simp only [Circ.place, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    exact ih m b' hb
  | forRangeH v lo hi b ih =>
    intro m c' h
    simp only [Circ.place, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    exact ih m b' hb
  | forRangeDown v hi b ih =>
    intro m c' h
    simp only [Circ.place, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    exact ih m b' hb

/-- two gadget tables agree on the gadget names `S`, and `S` is closed under calls -/
structure GenvAgree (genv1 genv2 : GadgetEnv) (S : List String) : Prop where
  find : ∀ n ∈ S, genv1.find n = genv2.find n
  closed : ∀ n ∈ S, ∀ d, genv1.find n = some d → ∀ x ∈ callNames d.body, x ∈ S
  resolve : ∀ n ∈ S, resolved n ∈ S

/-- **ELABORATION READS ONLY THE GADGETS IT CALLS.** -/
theorem instantiate_genv_congr {genv1 genv2 : GadgetEnv} {S : List String}
    (h : GenvAgree genv1 genv2 S) (aenv : ArrEnv) :
    ∀ (fuel : Nat) (env : VarEnv) (c : Circ), (∀ x ∈ callNames c, x ∈ S) →
      Circ.instantiate genv1 aenv fuel env c = Circ.instantiate genv2 aenv fuel env c := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ f ih =>
    intro env c hc
    cases c with
    | call n args m =>
      have hn : resolved n ∈ S := hc _ (by simp [callNames])
      have hfind := h.find _ hn
      simp only [resolved] at hfind hn
      simp only [Circ.instantiate]
      rw [hfind]
      cases hd : genv2.find (if isRev n then dropRev n else n) with
      | none => rfl
      | some d =>
        have hd1 : genv1.find (if isRev n then dropRev n else n) = some d := hfind.trans hd
        have hbody : ∀ x ∈ callNames (d.body.substE (d.params.zip
            (args.map (fun e ↦ GExpr.lit (e.eval env aenv))))), x ∈ S := by
          rw [callNames_substE]; exact h.closed _ hn d hd1
        have hX : Circ.instantiate genv1 aenv f env (if m.isId then d.body.substE (d.params.zip
              (args.map (fun e ↦ GExpr.lit (e.eval env aenv)))) else
              (Circ.place (m.freeze env aenv) (d.body.substE (d.params.zip
                (args.map (fun e ↦ GExpr.lit (e.eval env aenv)))))).getD
                (.call (if isRev n then dropRev n else n) args m))
            = Circ.instantiate genv2 aenv f env (if m.isId then d.body.substE (d.params.zip
              (args.map (fun e ↦ GExpr.lit (e.eval env aenv)))) else
              (Circ.place (m.freeze env aenv) (d.body.substE (d.params.zip
                (args.map (fun e ↦ GExpr.lit (e.eval env aenv)))))).getD
                (.call (if isRev n then dropRev n else n) args m)) := by
          apply ih
          by_cases hm : m.isId = true
          · rw [ite_eq_left hm]; exact hbody
          · rw [ite_eq_right hm]
            cases hp : Circ.place (m.freeze env aenv) (d.body.substE (d.params.zip
                (args.map (fun e ↦ GExpr.lit (e.eval env aenv))))) with
            | some c' => rw [Option.getD_some, callNames_place _ _ _ hp]; exact hbody
            | none =>
              rw [Option.getD_none]
              intro x hx
              simp only [callNames, List.mem_singleton] at hx
              subst hx
              exact h.resolve _ hn
        exact congrArg (fun X ↦ if isRev n = true then Circ.reverse X else X) hX
    | ite p a b =>
      have ha : ∀ x ∈ callNames a, x ∈ S := fun x hx ↦ hc x (by simp [callNames, hx])
      have hb : ∀ x ∈ callNames b, x ∈ S := fun x hx ↦ hc x (by simp [callNames, hx])
      simp only [Circ.instantiate, ih env a ha, ih env b hb]
    | seq a b =>
      have ha : ∀ x ∈ callNames a, x ∈ S := fun x hx ↦ hc x (by simp [callNames, hx])
      have hb : ∀ x ∈ callNames b, x ∈ S := fun x hx ↦ hc x (by simp [callNames, hx])
      simp only [Circ.instantiate, ih env a ha, ih env b hb]
    | cif q b => simp only [Circ.instantiate, ih env b hc]
    | cifPar v n q0 p0 b => simp only [Circ.instantiate, fun e => ih e b hc]
    | ctrl q b => simp only [Circ.instantiate, ih env b hc]
    | embed o b => simp only [Circ.instantiate, ih env b hc]
    | forRange v lo hi b =>
      simp only [Circ.instantiate]
      congr 1
      funext acc k
      rw [ih _ b hc]
    | forRangeH v lo hi b =>
      simp only [Circ.instantiate]
      congr 1
      funext k acc
      rw [ih _ b hc]
    | forRangeDown v hi b =>
      simp only [Circ.instantiate]
      congr 1
      funext acc k
      rw [ih _ b hc]
    | _ => rfl

/-! ### The define-table half, for `Block` -/

theorem assertionHolds_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel dim : Nat) (c : Ctx)
    (a : Option Assertion) (ha : ∀ x ∈ (a.map Assertion.appsOf).getD [], x ∈ S)
    (ρ : DensityMat dim) :
    AssertionHolds de1 fuel c dim a ρ ↔ AssertionHolds de2 fuel c dim a ρ := by
  unfold AssertionHolds postHolds
  cases a with
  | none => rfl
  | some post =>
    have hk : ∀ x ∈ Ket.appsOf post.ket, x ∈ S := by simpa using! ha
    simp only
    cases hw : Assertion.asWriter post with
    | some w =>
      have hkw : post.ket = Ket.w w := asWriter_spec hw
      have hwv : ∀ x ∈ Writer.appsOf w, x ∈ S := by rw [hkw] at hk; simpa [Ket.appsOf] using! hk
      exact satisfiesWriter_defEnv_congr de1 de2 S hag hcl fuel dim w hwv c ρ
    | none => exact satisfiesKetStab_defEnv_congr de1 de2 S hag hcl fuel dim post.ket hk c ρ

/-- **THE `Block` TRANSPORTS.**  Two define tables that agree on the names a row reaches give
the same `Block` obligation. -/
theorem block_defEnv_congr (de1 de2 : DefEnv) (S : List String)
    (hag : DefAgreeOn de1 de2 S) (hcl : DefClosedOn de1 S) (fuel : Nat) (bl : SpecBlock)
    (hbl : ∀ x ∈ SpecBlock.appsOf bl, x ∈ S) (hreq : ∀ x ∈ SProp'.appsOf bl.requires, x ∈ S)
    (dim : Nat) (C : BaseCom dim) (c : Ctx) :
    Block bl de1 fuel c dim C ↔ Block bl de2 fuel c dim C := by
  simp only [SpecBlock.appsOf] at hbl
  unfold Block
  refine underBinders_defEnv_congr de1 de2 S hag hcl fuel bl.binders (memL hbl) _ _ ?_ c
  intro d
  refine imp_congr (holds_defEnv_congr de1 de2 S hag hcl fuel _ hreq d) ?_
  unfold BlockAt Triple
  refine forall_congr' (fun ρ ↦ imp_congr ?_ ?_)
  · exact assertionHolds_defEnv_congr de1 de2 S hag hcl fuel dim d _ (memL (memR hbl)) ρ
  · exact assertionHolds_defEnv_congr de1 de2 S hag hcl fuel dim d _ (memR (memR hbl)) _

/-- **A PARSED ROW TRANSPORTS** to another artifact that declares the same gadget bodies, the
same spec text and the same defines on the names they reach. -/
theorem parsedCall_transport {genv1 genv2 : GadgetEnv} {Sg : List String}
    (hg : GenvAgree genv1 genv2 Sg) {de1 de2 : DefEnv} {Sd : List String}
    (hag : DefAgreeOn de1 de2 Sd) (hcl : DefClosedOn de1 Sd) {b1 b2 : SpecBlock} (hb : b1 = b2)
    (hbl : ∀ x ∈ SpecBlock.appsOf b1, x ∈ Sd) (hreq : ∀ x ∈ SProp'.appsOf b1.requires, x ∈ Sd)
    {aenv : ArrEnv} {F : Nat} {env : VarEnv} {call : Circ} (hcall : ∀ x ∈ callNames call, x ∈ Sg)
    {dim : Nat} {venv : List (String × Nat)} {fuel : Nat} {c : Ctx}
    (h : ∃ C : BaseCom dim, (elabAt genv1 aenv F env call).toBaseCom aenv dim venv 0 = some C
      ∧ Block b1 de1 fuel c dim C) :
    ∃ C : BaseCom dim, (elabAt genv2 aenv F env call).toBaseCom aenv dim venv 0 = some C
      ∧ Block b2 de2 fuel c dim C := by
  obtain ⟨C, hl, hB⟩ := h
  refine ⟨C, ?_, ?_⟩
  · rw [FormalRV.QParam.elabAt_eq_instantiate, ← instantiate_genv_congr hg aenv F env call hcall]
    exact hl
  · rw [← hb]
    exact (block_defEnv_congr de1 de2 Sd hag hcl fuel b1 hbl hreq dim C c).mp hB

#verify_clean instantiate_genv_congr
#verify_clean block_defEnv_congr
#verify_clean parsedCall_transport

end CxGenvCongr
