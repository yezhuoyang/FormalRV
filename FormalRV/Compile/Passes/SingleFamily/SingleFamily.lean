import FormalRV.Compile.Passes.Layout.LayoutCallM

/-!
# The single-family layout theorem is an instance of the family-table one

`run_sound_single` is the layout theorem for whole runs over one family `fam`, one protocol `π` and
one check count `n`, proved from `LayoutM.run_sound` at the one-family table: `fams = [fam]`,
`N = Select.singlePoint fam k dc`, `ProtocolM.single π`, `ck = fun _ ↦ n`. The transfer lemmas
(`Encoding.ofSingle`, `rel_single`, `sim_single`, `agrees_single`, `gadgetsLaid_single`,
`lays_single_fanOK`, `fcallOK_single`) carry the single-family encoding, relation, layout rules and fan
obligation to that table.

The instance carries `inFam` (no fused or readout leaf) for the program and its gadgets, as
`Select.veval_single` needs; `Passes.compile_sound` (`EndToEnd.lean`) is the full statement, fusions
included.
-/
set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (VProg VLeaf Operand VContext VGadget vLeaf vLeafL veval vWords
  vWordsL PLayout PFam singlePoint vWordsL_single veval_single VCallAlgebra rvDatabase Visible
  vbinders VClosed vbelow staticCtx)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Layout

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}

/-! ## §1. The encoding -/

theorem groundWord_single {f : GroundFactor} {w : Word}
    (h : groundWord (singlePoint fam k dc) dc lw k f = some w) :
    Layout.groundWord dc lw k f = some w ∧ (f.1 = fam ∨ f.1 = "LogicalAncilla") := by
  unfold groundWord at h
  unfold Layout.groundWord
  by_cases hA : f.1 = "LogicalAncilla"
  · rw [ite_eq_left hA] at h
    rw [ite_eq_left hA]
    exact ⟨h, Or.inr hA⟩
  · rw [ite_eq_right hA] at h
    rw [ite_eq_right hA]
    by_cases hf : fam = f.1
    · have hl : (singlePoint fam k dc).lookup f.1 = some ⟨fam, k, 0, dc⟩ := by
        simp [PLayout.lookup, singlePoint, hf]
      rw [hl] at h
      simp only [Nat.zero_add] at h
      refine ⟨?_, Or.inl hf.symm⟩
      by_cases hc : f.2.1 * k + f.2.2.1 < lw ∧ f.2.1 * k + f.2.2.1 < dc
      · simp only [hc, and_self, ite_true] at h ⊢
        exact h
      · have hc' : ¬ (f.2.1 * k + f.2.2.1 < dc ∧ f.2.1 * k + f.2.2.1 < lw ∧
            f.2.1 * k + f.2.2.1 < dc) := fun h3 ↦ hc ⟨h3.2.1, h3.1⟩
        rw [ite_eq_right hc'] at h
        cases h
    · have hl : (singlePoint fam k dc).lookup f.1 = none := by
        simp [PLayout.lookup, singlePoint, hf]
      rw [hl] at h
      cases h

theorem groundWords_single : ∀ {t : List GroundFactor} {words : List Word},
    groundWords (singlePoint fam k dc) dc lw k t = some words →
      Layout.groundWords dc lw k t = some words ∧ ∀ f ∈ t, f.1 = fam ∨ f.1 = "LogicalAncilla"
  | [], words, h => ⟨h, by simp⟩
  | f :: t, words, h => by
      simp only [groundWords, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨w, hw, ws, hws, rfl⟩ := h
      obtain ⟨h1, hf⟩ := groundWord_single hw
      obtain ⟨h2, hfs⟩ := groundWords_single (t := t) (words := ws) hws
      refine ⟨?_, ?_⟩
      · simp only [Layout.groundWords] at h2
        simp [Layout.groundWords, List.mapM_cons, h1, h2]
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hf
        · exact hfs g hg

/-- **A single-family encoding is an encoding over the one-family layout.** -/
noncomputable def Encoding.ofSingle (E : Layout.Encoding M fam dc lw k) :
    Encoding M (singlePoint fam k dc) dc lw k where
  V := E.V
  isometry := E.isometry
  logical := fun t words P hw hP ↦
    E.logical t words P (groundWords_single hw).2 (groundWords_single hw).1 hP
  deliver := E.deliver
  deliverPlus := E.deliverPlus

theorem rel_single (E : Layout.Encoding M fam dc lw k) {env : Env} {Γ : LState} {s : SState lw}
    {t : TState width} : Rel (Encoding.ofSingle E) env Γ s t ↔ Layout.Rel E env Γ s t :=
  ⟨fun h ↦ ⟨h.quantum, h.seam, h.holds, h.fresh, h.mirror⟩,
    fun h ↦ ⟨h.quantum, h.seam, h.holds, h.fresh, h.mirror⟩⟩

theorem sim_single (E : Layout.Encoding M fam dc lw k) {env : Env} {Γ : LState}
    {S : List (SState lw)} {T : List (TState width)}
    (h : Sim (Encoding.ofSingle E) env Γ S T) : Layout.Sim E env Γ S T := by
  obtain ⟨hidle, T', hmix, hrel⟩ := h
  exact ⟨hidle, T', hmix, hrel.imp fun _ _ hr ↦ (rel_single E).mp hr⟩

/-! ## §2. Agreement, operands, gadgets -/

theorem agrees_single {vctx : VContext} {env : Env} (h : Layout.Agrees fam vctx env) :
    Agrees [fam] vctx env :=
  ⟨h.arrays, fun F hF ↦ by rw [List.mem_singleton.mp hF]; exact h.family, h.lfam, h.scalars⟩

/-- The operand obligation, over the one-family layout. -/
theorem leavesOK_single {callOK callOK' : VContext → String → List IdxExpr → IdxExpr → Prop}
    (hcall : ∀ vctx g args δ, callOK vctx g args δ → callOK' vctx g args δ) :
    ∀ (v : VProg) (vctx : VContext), v.inFam fam →
      Layout.LeavesOK dc lw k callOK vctx v →
      LeavesOK (singlePoint fam k dc) dc lw callOK' vctx v := by
  intro v
  induction v with
  | skip => intro _ _ _; trivial
  | leaf l =>
      intro vctx hin h
      cases l with
      | measure ops dst =>
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx ops hin] using! h
      | frame ops => simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx ops hin] using! h
      | condFrame site ops =>
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx ops hin] using! h
      | rotate ng ops exp magic al ah cl ch =>
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx ops hin] using! h
      | prepare sp slot => exact h
      | readout _ _ _ => exact False.elim hin
      | fused _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hin
      | fusedH _ _ _ _ _ => exact False.elim hin
      | hadamard _ _ _ => exact False.elim hin
      | fusedPair _ _ _ _ _ _ _ => exact False.elim hin
      | ccz _ _ _ _ _ => exact False.elim hin
      | toffoli _ _ _ _ _ _ _ _ _ => exact False.elim hin
  | seq a b iha ihb =>
      intro vctx hin h
      exact ⟨iha vctx hin.1 h.1, ihb vctx hin.2 h.2⟩
  | forRange x lo hi b ih =>
      intro vctx hin h i hi'
      exact ih _ hin (h i hi')
  | forDown x hi b ih =>
      intro vctx hin h i hi'
      exact ih _ hin (h i hi')
  | ite p a b iha ihb =>
      intro vctx hin h
      simp only [LeavesOK, Layout.LeavesOK] at h ⊢
      split
      · rename_i hp; rw [ite_eq_left hp] at h; exact iha vctx hin.1 h
      · rename_i hp; rw [ite_eq_right hp] at h; exact ihb vctx hin.2 h
  | guard site b ih =>
      intro vctx hin h
      exact ih vctx hin h
  | call g args δ =>
      intro vctx _ h
      exact hcall vctx g args δ h

theorem callOK_single {P : VarEnv} {vgs : List VGadget}
    (hfam : ∀ vg ∈ vgs, vg.body.inFam fam) :
    ∀ (n : Nat) (vctx : VContext) (g : String) (args : List IdxExpr) (δ : IdxExpr),
      Layout.CallOK dc lw k P vgs n vctx g args δ →
      CallOK (singlePoint fam k dc) dc lw P vgs n vctx g args δ
  | 0, _, _, _, _, _ => trivial
  | n + 1, vctx, g, args, δ, h => by
      intro vg hvg
      have hm := List.mem_of_find?_eq_some hvg
      exact leavesOK_single (callOK_single hfam n) vg.body _ (hfam vg hm)
        (h vg hvg)

variable {π : Protocol} {n : Nat} {sums : String → Option GSum}

/-! ## §1b. The single-family rules emit no fan range

The one-family rules have no fan rule, so every program they lay out, and every gadget body
they lay out, meets the fan obligation (`FanOK`) outright. -/

open FormalRV.Compile.Passes.QecSemantics (FanOK FCallOK fanOK_leaf fanOK_conv') in
/-- **A single-family derivation meets the fan obligation**, given it of the calls it makes. -/
theorem lays_single_fanOK {width : Nat} {C : IdxExpr} {F : List Fact} {Γ Γ' : LState} {v : VProg}
    {q : Prog} (h : Layout.Lays fam π n sums C F Γ v q Γ') (M : Model (Fin (2 ^ width)))
    (wire : QecSemantics.GroundFactor → Prop) (fcallOK : Env → String → List IdxExpr → Prop)
    (hcall : ∀ g sg, sums g = some sg → ∀ env args, fcallOK env g args) :
    ∀ env, FanOK M wire fcallOK env q := by
  induction h with
  | seq _ _ iha ihb => exact fun env ↦ ⟨iha env, ihb env⟩
  | guard hs hread hbody ih => exact ih
  | guardSrc hs hmir hbody ih => exact ih
  | ite g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC ha hb hgv₁ hev₂ iha ihb =>
      exact fun env ↦ ⟨fun _ _ ↦ iha _, fun _ _ ↦ ihb _⟩
  | iteTrue hp _ ih => exact ih
  | iteFalse hp _ ih => exact ih
  | forRange W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hbody hex hexn hpitch last hlast ih =>
      exact fun env _ _ ↦ ih _
  | forDown W hvd hk' hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC hbody hpitch last hlast
      ih => exact fun env _ _ _ _ ↦ ih _
  | @call _ _ g args δ sg hfind hlen hargs hδ hrank hmir => exact fun env ↦ hcall g sg hfind env _
  | @selfCall _ _ g args δ sg ri hfind hrec hlen hargs hδ hrank hpos hmir =>
      exact fun env ↦ hcall g sg hfind env _
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir hbody ih => exact ih
  | conv _ hc ih => exact ih
  | @prepare _ _ sp slot _ =>
      cases sp <;> exact fun env ↦ fanOK_leaf M wire fcallOK _ env rfl rfl
  | _ => exact fun env ↦ fanOK_leaf M wire fcallOK _ env rfl rfl

open FormalRV.Compile.Passes.QecSemantics (FanOK FCallOK fanOK_conv' fcallOK_respects) in
/-- **Calls into single-family gadgets meet the fan obligation**, at every call budget. -/
theorem fcallOK_single {width : Nat} {rd : String → List String} {vgs : List VGadget}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : Layout.GadgetsLaid fam π n sums rd vgs qgs) (M : Model (Fin (2 ^ width)))
    (wire : QecSemantics.GroundFactor → Prop) :
    ∀ fuel g sg, sums g = some sg → ∀ env args, FCallOK M wire qgs fuel env g args
  | 0, _, _, _, _, _ => trivial
  | fuel + 1, g, sg, hfind, env, args => by
      intro qg hqg callee _
      obtain ⟨vg, qg', hvf, hqf, _, _, ⟨qb, hl, hconv⟩, _⟩ := hlaid g sg hfind
      rw [hqg] at hqf
      cases hqf
      exact fanOK_conv' M wire (fcallOK_respects M wire qgs fuel) hconv
        (lays_single_fanOK hl M wire _ (fun g' sg' h' env' args' ↦
          fcallOK_single hlaid M wire fuel g' sg' h' env' args') callee)


theorem gadgetsLaid_single {R : String → List String} {vgs : List VGadget} {qgs : List Gadget}
    (h : Layout.GadgetsLaid fam π n sums R vgs qgs) :
    GadgetsLaid [fam] (ProtocolM.single π) (fun _ ↦ n) sums R vgs qgs := by
  intro g sg hsg
  obtain ⟨vg, qg, hv, hq, hp, ⟨f₁, f₂, h₁, h₂, hfs⟩, ⟨q, hlays, hconv⟩, rest⟩ := h g sg hsg
  exact ⟨vg, qg, hv, hq, hp, ⟨f₁, f₂, [], h₁, h₂, by simp, rfl, by simpa using! hfs⟩,
    ⟨q, lays_of_single hlays, hconv⟩, rest⟩

/-! ## §3. The single-family theorem -/

/-- **The layout theorem for whole runs over one family**, from the family-table theorem (core rules):
the single family is the one-family table. -/
theorem run_sound_single (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = n)
    (hR : 0 < π.rounds) (hk : 0 < k) (E : Layout.Encoding M fam dc lw k)
    {R : String → List String} {P : VarEnv} {vgs : List VGadget} {qgs : List Gadget}
    (hlaid : Layout.GadgetsLaid fam π n sums R vgs qgs)
    (hfamg : ∀ vg ∈ vgs, vg.body.inFam fam)
    (hclosed : VClosed R vgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) {m : Nat}
    {C : IdxExpr} {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Layout.Lays fam π n sums C [] Γ v q Γ') (hfamv : v.inFam fam)
    (vctx : VContext) (env : Env) (hA : Layout.Agrees fam vctx env)
    (hvis : Visible (vbelow R v) P vctx)
    (hglob : env.globals = P) (hbind : ∀ x ∈ vbinders v, x ∉ vbelow R v)
    (hok : Layout.LeavesOK dc lw k (Layout.CallOK dc lw k P vgs m) vctx v)
    (hq : QOK M (QCallOK M qgs m) env q)
    (hC : env.eval C ≤ m) (s : SState lw) (t : TState width) (hr : Layout.Rel E env Γ s t) :
    ∃ S' T', veval (vLeaf dc lw k) vgs m vctx v s = .ok S' ∧ run M qgs m env q t = .ok T' ∧
      Layout.Sim E env Γ' S' T' := by
  obtain ⟨S', T', hS, hT, hsim⟩ := run_sound (fams := [fam]) (πm := ProtocolM.single π)
    (ck := fun _ ↦ n) hM hchecks hR hk (Encoding.ofSingle E) (gadgetsLaid_single hlaid)
    hclosed hRg (lays_of_single h) vctx env (agrees_single hA) hvis hglob hbind
    (leavesOK_single (callOK_single hfamg m) v vctx hfamv hok) hq
    (lays_single_fanOK h M _ _ (fcallOK_single hlaid M _ m) env) hC s t
    ((rel_single E).mpr hr)
  refine ⟨S', T', ?_, hT, sim_single E hsim⟩
  rw [← veval_single (fam := fam) (k := k) (dc := dc) (lw := lw) hfamg m vctx v hfamv]
  exact hS

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean groundWords_single
open FormalRV.Compile.Passes.LayoutM in
#verify_clean leavesOK_single
open FormalRV.Compile.Passes.LayoutM in
#verify_clean gadgetsLaid_single
open FormalRV.Compile.Passes.LayoutM in
#verify_clean run_sound_single
