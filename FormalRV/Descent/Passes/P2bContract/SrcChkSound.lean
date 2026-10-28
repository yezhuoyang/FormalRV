import FormalRV.Descent.Passes.P2bContract.SrcChk

/-!
# Soundness of the source checker `srcChk`

This module proves `srcChk_sound`: when `srcChk` accepts a source circuit whose calls are defined
(`callOK`), every wire of a lowered execution `C` (`GAt`) is in the checked wire list, and a
control-free walk certifies that `C` is well typed (`ChkFacts`).  The helper lemmas `gateOK_one`,
`gateOK_two` and `gateOK_three` decode the checker's per-gate bound and distinctness test.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b
open FormalRV.Framework.BaseUCom (WellTyped_seq_iff WellTyped_app1_iff WellTyped_app2_iff)

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

theorem gateOK_one {bd w : Nat} (hbd : bd ≤ dim) (h : gateOK bd [w] = true) : w < dim := by
  have : w < bd := by simpa [gateOK] using h
  omega

theorem gateOK_two {bd a b : Nat} (hbd : bd ≤ dim) (h : gateOK bd [a, b] = true) :
    a < dim ∧ b < dim ∧ a ≠ b := by
  simp [gateOK] at h; omega

theorem gateOK_three {bd a b t : Nat} (hbd : bd ≤ dim) (h : gateOK bd [a, b, t] = true) :
    a < dim ∧ b < dim ∧ t < dim ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t := by
  simp [gateOK] at h; omega

/-- **The checker is sound**: every wire of a source execution is in the checked list, and a
control-free walk certifies a well-typed execution. -/
theorem srcChk_sound (hgs : GadgetsOK gs) {bd : Nat} (hbd : bd ≤ dim) :
    ∀ (F : Nat) (env : VarEnv) (off : Nat) (c : Circ) (C : BaseCom dim) (r : List Nat × Bool),
      callOK gs c = true → GAt gs ae dim env off c C → srcChk gs ae bd F env off c = some r →
      ChkFacts C r := by
  intro F
  induction F with
  | zero => intro _ _ _ _ _ _ _ h; simp [srcChk] at h
  | succ F ih =>
    intro env off c C r hc hC hr
    cases c with
    | skip =>
        simp only [srcChk, Option.some.injEq] at hr; subst hr
        rw [GAt.skip_inv hC]
        exact ⟨fun w hw ↦ absurd hw (by simp [allW]), fun _ ↦ trivial⟩
    | X q =>
        simp only [srcChk] at hr
        split at hr
        · rename_i hg
          simp only [Option.some.injEq] at hr; subst hr
          rw [GAt.unique hC (gat_X gs ae dim env off q)]
          exact ⟨fun w hw ↦ by simpa [allW, BaseUCom.X, UCom.support] using hw,
            fun _ ↦ (WellTyped_app1_iff _ _).mpr (gateOK_one hbd hg)⟩
        · cases hr
    | H q =>
        simp only [srcChk] at hr
        split at hr
        · rename_i hg
          simp only [Option.some.injEq] at hr; subst hr
          rw [GAt.unique hC (gat_H gs ae dim env off q)]
          exact ⟨fun w hw ↦ by simpa [allW, BaseUCom.H, UCom.support] using hw,
            fun _ ↦ (WellTyped_app1_iff _ _).mpr (gateOK_one hbd hg)⟩
        · cases hr
    | Rz q k =>
        simp only [srcChk] at hr
        split at hr
        · rename_i hg
          simp only [Option.some.injEq] at hr; subst hr
          rw [GAt.unique hC (gat_Rz gs ae dim env off q k)]
          exact ⟨fun w hw ↦ by simpa [allW, BaseUCom.Rz, UCom.support] using hw,
            fun _ ↦ (WellTyped_app1_iff _ _).mpr (gateOK_one hbd hg)⟩
        · cases hr
    | CX a b =>
        simp only [srcChk] at hr
        split at hr
        · rename_i hg
          simp only [Option.some.injEq] at hr; subst hr
          rw [GAt.unique hC (gat_CX gs ae dim env off a b)]
          exact ⟨fun w hw ↦ by simpa [allW, BaseUCom.CNOT, UCom.support] using hw,
            fun _ ↦ (WellTyped_app2_iff _ _ _).mpr (gateOK_two hbd hg)⟩
        · cases hr
    | CCX a b t =>
        simp only [srcChk] at hr
        split at hr
        · rename_i hg
          simp only [Option.some.injEq] at hr; subst hr
          rw [GAt.unique hC (gat_CCX gs ae dim env off a b t)]
          obtain ⟨ha, hb, ht, hab, hat, hbt⟩ := gateOK_three hbd hg
          refine ⟨fun w hw ↦ ?_, fun _ ↦
            FormalRV.Framework.BaseUCom.CCX_well_typed _ _ _ ha hb ht hab hat hbt⟩
          rcases mem_support_CCX _ _ _ w hw with h | h | h <;> simp [h]
        · cases hr
    | measure q k =>
        simp only [srcChk] at hr
        split at hr
        · rename_i hg
          simp only [Bool.and_eq_true] at hg
          simp only [Option.some.injEq] at hr; subst hr
          rw [GAt.unique hC (gat_measure env off q k)]
          refine ⟨fun w hw ↦ by simpa [allW, BaseUCom.X, UCom.support] using hw, fun _ ↦ ?_⟩
          exact ⟨(WellTyped_app1_iff _ _).mpr (gateOK_one hbd hg.2), trivial⟩
        · cases hr
    | cif k b =>
        simp only [srcChk, Option.map_eq_some_iff] at hr
        obtain ⟨r', hr', rfl⟩ := hr
        obtain ⟨B, hB, rfl⟩ := GAt.cif_iff.mp hC
        simp only [callOK] at hc
        obtain ⟨h1, h2⟩ := ih env off b B r' hc hB hr'
        refine ⟨fun w hw ↦ ?_, fun hb ↦ ⟨h2 hb, trivial⟩⟩
        simp only [allW, List.append_nil, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h1 w hw)
    | ctrl cw b =>
        by_cases hrz : ∃ q k, b = .Rz q k
        · obtain ⟨q, k, rfl⟩ := hrz
          simp only [srcChk, Option.some.injEq] at hr; subst hr
          rw [GAt.unique hC (gat_crz gs ae dim env off cw q k)]
          refine ⟨fun w hw ↦ ?_, fun h ↦ absurd h (by simp)⟩
          simp only [allW, crzU, BaseUCom.Rz, BaseUCom.CNOT, UCom.support, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          tauto
        · have hb : ∀ q k, b ≠ .Rz q k := fun q k e ↦ hrz ⟨q, k, e⟩
          rw [srcChk_ctrl hb] at hr
          split at hr
          · rename_i hrh
            simp only [Option.map_eq_some_iff] at hr
            obtain ⟨r', hr', rfl⟩ := hr
            obtain ⟨B, hB, hCB⟩ := gat_ctrl_inv hrh hC
            simp only [callOK] at hc
            obtain ⟨h1, -⟩ := ih env off b B r' hc hB hr'
            refine ⟨fun w hw ↦ ?_, fun h ↦ absurd h (by simp)⟩
            rw [allW_eq_leafWires_of_measFree C (measFree_tgt_of_control? B C hCB)] at hw
            rcases Com.leafWires_control? _ B C hCB w hw with ⟨rfl, -⟩ | hw'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (h1 w (leafWires_sub_allW B w hw'))
          · cases hr
    | embed o b =>
        simp only [srcChk] at hr
        simp only [callOK] at hc
        exact ih env _ b C r hc (GAt.embed_iff.mp hC) hr
    | seq a b =>
        simp only [srcChk] at hr
        simp only [callOK, Bool.and_eq_true] at hc
        obtain ⟨A, B, hA, hB, rfl⟩ := hC.seq_inv
        cases ha : srcChk gs ae bd F env off a with
        | none => simp [ha] at hr
        | some ra =>
          cases hb : srcChk gs ae bd F env off b with
          | none => simp [ha, hb] at hr
          | some rb =>
            obtain ⟨x, p⟩ := ra
            obtain ⟨y, q⟩ := rb
            simp only [ha, hb, Option.some.injEq] at hr
            subst hr
            obtain ⟨a1, a2⟩ := ih env off a A _ hc.1 hA ha
            obtain ⟨b1, b2⟩ := ih env off b B _ hc.2 hB hb
            refine ⟨fun w hw ↦ ?_, fun h ↦ ?_⟩
            · rcases List.mem_append.mp hw with hw | hw
              · exact List.mem_append_left _ (a1 w hw)
              · exact List.mem_append_right _ (b1 w hw)
            · simp only [Bool.and_eq_true] at h
              exact ⟨a2 h.1, b2 h.2⟩
    | ite p a b =>
        simp only [srcChk] at hr
        simp only [callOK, Bool.and_eq_true] at hc
        rw [GAt.ite_iff] at hC
        cases hp : p.eval env ae
        · simp only [hp, Bool.false_eq_true, if_false] at hr hC
          exact ih env off b C r hc.2 hC hr
        · simp only [hp, if_true] at hr hC
          exact ih env off a C r hc.1 hC hr
    | forRange v lo hi b =>
        simp only [srcChk] at hr
        simp only [callOK] at hc
        obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp hC
        refine facts_foldl X r _ _ ⟨fun w hw ↦ absurd hw (by simp [allW]), fun _ ↦ trivial⟩
          (fun k hk ↦ ?_)
        obtain ⟨x, hx, hw, hf⟩ := collect2_mem _ _ r hr k hk
        obtain ⟨x1, x2⟩ := ih _ off b (X k) x hc (hX k (List.mem_range.mp hk)) hx
        exact ⟨fun w hw' ↦ hw w (x1 w hw'), fun h ↦ x2 (hf h)⟩
    | forRangeH v lo hi b =>
        simp only [srcChk] at hr
        simp only [callOK] at hc
        obtain ⟨X, hX, rfl⟩ := GAt.forRangeH_iff.mp hC
        refine facts_foldr X r _ (fun k hk ↦ ?_)
        obtain ⟨x, hx, hw, hf⟩ := collect2_mem _ _ r hr k hk
        obtain ⟨x1, x2⟩ := ih _ off b (X k) x hc (hX k (List.mem_range.mp hk)) hx
        exact ⟨fun w hw' ↦ hw w (x1 w hw'), fun h ↦ x2 (hf h)⟩
    | forRangeDown v hi b =>
        simp only [srcChk] at hr
        simp only [callOK] at hc
        obtain ⟨X, hX, rfl⟩ := GAt.forRangeDown_iff.mp hC
        refine facts_foldl X r _ _ ⟨fun w hw ↦ absurd hw (by simp [allW]), fun _ ↦ trivial⟩
          (fun k hk ↦ ?_)
        have hk' : k ∈ List.range (hi.eval env ae) := List.mem_reverse.mp hk
        obtain ⟨x, hx, hw, hf⟩ := collect2_mem _ _ r hr k hk'
        obtain ⟨x1, x2⟩ := ih _ off b (X k) x hc (hX k (List.mem_range.mp hk')) hx
        exact ⟨fun w hw' ↦ hw w (x1 w hw'), fun h ↦ x2 (hf h)⟩
    | call n args m =>
        obtain ⟨d, hd, hrv, hm, -⟩ := callOK_call hc
        have hm' := isId_eq hm
        subst hm'
        simp only [srcChk, hd] at hr
        have hC' := (GAt.call_iff gs ae dim hgs hd hrv env off C).mp hC
        exact ih _ off d.body C r (hgs.1 n d hd) hC' hr
    | prim n a => simp [srcChk] at hr
    | cifPar v n k q b => simp [srcChk] at hr

end FormalRV.Descent.Passes.P2bContract
