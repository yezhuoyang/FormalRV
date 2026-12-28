import FormalRV.Compile.Passes.Select.SelectLayout.Families

/-!
# L4 over a multi-family layout: operand selection with symbolic family ranges

Design: `docs/design/YOKED_COLD_STORAGE_PROPOSAL.md` §3 P2, and
`docs/design/QPPM_TO_QEC_PASSES.md` §3.2 and §8.1.  OCaml twin: `Code_layout.place`,
`Code_layout.resolve`, `Data_footprint.assign` and `Lower_select.operand`.

A layout `L` is a list of families `(F, k, LO, HI)`, the endpoints expressions over the
program's parameters.  Every gadget has a mode `μ g`:

* `placed F` — its body reads data wire `rv_database + w`, and maps it by `F`'s own map
  `w ↦ (F, (w ∸ LO_F)/k_F, (w ∸ LO_F) mod k_F)`;
* `global` — its wires are absolute (data base `0`), and each operand takes the family the
  compiler chose for it (`sel`, the interval analysis of `Code_layout.resolve`);
* `free` — it addresses no data wire.

The program body is `global`.  The family choice and the footprint analysis are the compiler's
and are not trusted: Lean checks at the parameter point, at every data operand the selected
program reaches, that the chosen family's range holds the wire and that its endpoint has its
point value (`InFamilies`, decided by `famsB`).  No symbolic inequality is proved here.

* `selectL_iff`: the rules `SelectsL` are exactly the graph of the function `selectL`.
* `soundL`: the VQEC semantics over the layout (`vLeafL`, family `F`'s operand `(b, l)` is
  wire `LO_F + b·k_F + l`, refused outside `[LO_F, HI_F)`) of a selected program equals the
  source semantics, at every call budget.
* `placed_eq_global`, `operand_is_global`: on a well-formed layout at a point, a placed map
  agrees with the global map on every wire the family holds.  `block_lt`: the block index is
  below the family's block count.  `placeL_eq`: family `i` starts at `Σ_{j<i} (HI_j − LO_j)`.
* The single-family selection is `selectL` at the one family `[(fam, k, 0, dataCapacity)]`, and
  the single-family VQEC semantics is `vLeafL` there (`select_single`, `selects_iff_single`,
  `veval_single`, `inFam_single`).

`SelectLayout.Families` holds the first part of this development.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.Core.Symbolic (ScalarEnv NExpr)
open FormalRV.Compile.CanonicalSourceExecution (Word product sourceWord sourceWords)
open FormalRV.Compile.AddressedPauliMatrix (Density)

/-! ## §6. Soundness -/

theorem agreeL_bind {π : Mode} {ctx : Context} {vctx : VContext} {δ : GExpr}
    (hA : AgreeL π ctx vctx δ) (v : String) (hv : v ∉ δ.freeVars []) (hvr : v ≠ rvDatabase)
    (x : Nat) :
    AgreeL π { ctx with env := (v, x) :: ctx.env } { vctx with env := (v, x) :: vctx.env } δ := by
  refine ⟨by simp [hA.1], hA.2.1, fun hπ ↦ ?_⟩
  exact (agree_bind ⟨hA.1, hA.2.1, hA.2.2 hπ⟩ v hv hvr x).2.2

theorem agreeL_embed {π : Mode} {ctx : Context} {vctx : VContext} {δ e : GExpr}
    (hA : AgreeL π ctx vctx δ) (he : free e = true) :
    AgreeL π (ctx.embedded e) vctx (δ.add e) := by
  refine ⟨hA.1, hA.2.1, fun hπ ↦ ?_⟩
  exact (agree_embed ⟨hA.1, hA.2.1, hA.2.2 hπ⟩ he).2.2

theorem eval_var_rv (c : VContext) : c.eval (.var rvDatabase) = c.base := by
  simp [VContext.eval, VContext.scope, NExpr.eval]

/-- **The callee agrees** in its own mode, for every admitted call. -/
theorem agreeL_call {π : Mode} {ctx : Context} {vctx : VContext} {δ : GExpr}
    (hA : AgreeL π ctx vctx δ) (μ : String → Mode) (nm : String)
    (hadm : callAdm μ π δ nm = true) (g : PPMGadget) (vg : VGadget) (hp : vg.params = g.params)
    (args : List GExpr) (hargs : args.all free = true) :
    AgreeL (μ nm) (ctx.called g args MapExpr.idM) (vctx.called vg args δ) (μ nm).base := by
  have hmap : args.map vctx.eval = args.map ctx.index := by
    apply List.map_congr_left
    intro e he
    exact eval_free_w hA.1 hA.2.1 (List.all_eq_true.mp hargs e he)
  refine ⟨?_, hA.2.1, fun hμ ↦ ?_⟩
  · simp only [VContext.called, Context.called, hp, hmap, hA.1]
  · have hπ : π ≠ .free := by
      rintro rfl
      simp only [callAdm] at hadm
      split at hadm <;> simp_all
    have hAg : Agree ctx vctx δ := ⟨hA.1, hA.2.1, hA.2.2 hπ⟩
    have hc := (agree_call hAg g vg hp args hargs).2.2
    intro i
    rw [hc i]
    cases hm : μ nm with
    | free => exact absurd hm hμ
    | placed F => rfl
    | global =>
        simp only [callAdm, hm] at hadm
        cases π with
        | global =>
            have hz : vctx.eval δ = 0 := zeroB_eval _ _ δ hadm
            simp only [Mode.base, eval_var_rv, VContext.called, hz]
            simp [VContext.eval, NExpr.eval]
        | placed _ => simp at hadm
        | free => exact absurd rfl hπ

theorem runIndices_congr_mem {α : Type*} (f g : Nat → Step α) :
    ∀ (is : List Nat), (∀ i ∈ is, f i = g i) → runIndices f is = runIndices g is
  | [], _ => rfl
  | i :: is, h => by
      funext s
      simp only [runIndices]
      rw [h i (List.mem_cons.mpr (Or.inl rfl)),
        runIndices_congr_mem f g is (fun j hj ↦ h j (List.mem_cons_of_mem i hj))]

section Sound

variable {L : FamLayout} {sel : Chooser} {μ : String → Mode} {N : PLayout} {dc lw : Nat}

/-- **Structural soundness.**  Given call algebras that agree on agreeing contexts at admitted
calls, every derivation preserves the body semantics wherever the obligation holds. -/
theorem evalBodyL_sound (ca : CallAlgebra (Density lw)) (cb : VCallAlgebra (Density lw))
    (callOK : VContext → String → List GExpr → GExpr → Prop)
    (hcall : ∀ π ctx vctx δ name args, AgreeL π ctx vctx δ → callAdm μ π δ name = true →
      args.all free = true → callOK vctx name args δ →
      cb vctx name args δ = ca ctx name args MapExpr.idM)
    {π : Mode} {bs : Binders} {δ : GExpr} {p : QParamPPMAST} {v : VProg}
    (h : SelectsL L sel μ π bs δ p v) :
    reservedFree p = true → ∀ ctx vctx, AgreeL π ctx vctx δ →
      InFamBody L sel N dc callOK π bs δ vctx p →
      vevalBody (vLeafL N dc lw) cb vctx v =
        evalBody (CanonicalPreparation.sourceLeaf dc lw) ca ctx p := by
  induction h with
  | nop => intro _ _ _ _ _; rfl
  | app _ _ iha ihb =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, evalBody, iha hfree.1 ctx vctx hA hok.1, ihb hfree.2 ctx vctx hA hok.2]
  | @forRange bs δ w lo hi b b' hw _ ih =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfree
      obtain ⟨⟨⟨hwr, hlo⟩, hhi⟩, hb⟩ := hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, evalBody]
      rw [eval_free_w hA.1 hA.2.1 hlo, eval_free_w hA.1 hA.2.1 hhi] at hok ⊢
      apply congrFun
      apply runIndices_congr_mem
      intro i hi
      exact ih hb _ _ (agreeL_bind hA w hw hwr (ctx.index lo + i)) (hok i (List.mem_range.mp hi))
  | @forRangeDown bs δ w hi b b' hw _ ih =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfree
      obtain ⟨⟨hwr, hhi⟩, hb⟩ := hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, evalBody]
      rw [eval_free_w hA.1 hA.2.1 hhi] at hok ⊢
      apply congrFun
      apply runIndices_congr_mem
      intro i hi
      exact ih hb _ _ (agreeL_bind hA w hw hwr i)
        (hok i (List.mem_range.mp (List.mem_reverse.mp hi)))
  | @ite bs δ pr a b a' b' _ _ iha ihb =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      have hp := pred_free_w hA.1 hA.2.1 hfree.1.1
      funext s
      simp only [vevalBody, evalBody, hp]
      rw [hp] at hok
      by_cases hc : pr.eval ctx.env ctx.aenv = true
      · rw [ite_eq_left hc] at hok; rw [ite_eq_left hc, ite_eq_left hc]
        exact congrFun (iha hfree.1.2 ctx vctx hA hok) s
      · rw [ite_eq_right hc] at hok; rw [ite_eq_right hc, ite_eq_right hc]
        exact congrFun (ihb hfree.2 ctx vctx hA hok) s
  | @condFrame bs δ site ps ops hops =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, vLeafL, evalBody, eval_free_w hA.1 hA.2.1 hfree.1]
      split
      · exact frame_eqL (vWordsL_operandsL hA ps ops hops hfree.2 hok) s
      · rfl
  | @cond bs δ site b b' _ _ ih =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, evalBody, eval_free_w hA.1 hA.2.1 hfree.1, ih hfree.2 ctx vctx hA hok]
  | @embed bs δ e b b' _ ih =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [evalBody]
      exact congrFun (ih hfree.2 _ _ (agreeL_embed hA hfree.1) hok) s
  | @call bs δ g args hadm =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      exact congrFun (hcall _ ctx vctx δ g args hA hadm hfree.1 hok) s
  | @measP bs δ ps d ops hops =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, vLeafL, evalBody, vWordsL_operandsL hA ps ops hops hfree.1 hok,
        eval_free_w hA.1 hA.2.1 hfree.2]
      rfl
  | @frameP bs δ ps ops hops =>
      intro hfree ctx vctx hA hok
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, vLeafL, evalBody]
      exact frame_eqL (vWordsL_operandsL hA ps ops hops hfree hok) s
  | @prepMagic bs δ sp d =>
      intro hfree ctx vctx hA _
      funext s
      simp only [vevalBody, vLeafL, evalBody, eval_free_w hA.1 hA.2.1 hfree]
      rfl
  | @ppmRot bs δ ng ps exp magic al ah cl ch ops hops =>
      intro hfree ctx vctx hA hok
      simp only [reservedFree, Bool.and_eq_true] at hfree
      simp only [InFamBody] at hok
      funext s
      simp only [vevalBody, vLeafL, evalBody, vWordsL_operandsL hA ps ops hops hfree.1 hok,
        eval_free_w hA.1 hA.2.1 hfree.2]
      rfl

theorem find_selectedL {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : GadgetsSelectL L sel μ gs vgs) (nm : String) :
    (gs.find? (fun g ↦ g.name == nm) = none ∧ vgs.find? (fun g ↦ g.name == nm) = none) ∨
    ∃ g vg, gs.find? (fun g ↦ g.name == nm) = some g ∧
      vgs.find? (fun g ↦ g.name == nm) = some vg ∧ g.name = nm ∧
      vg.name = g.name ∧ vg.params = g.params ∧ reservedFree g.body = true ∧
      SelectsL L sel μ (μ g.name) [] (μ g.name).base g.body vg.body := by
  induction hg with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons g vg rest vrest hr _ ih =>
      obtain ⟨hn, hp, hf, hb⟩ := hr
      by_cases hm : g.name = nm
      · right
        exact ⟨g, vg, by simp [List.find?, hm], by simp [List.find?, hn, hm], hm, hn, hp, hf, hb⟩
      · have h1 : (g.name == nm) = false := by simpa using hm
        have h2 : (vg.name == nm) = false := by simpa [hn] using hm
        simp only [List.find?, h1, h2]
        exact ih

/-- **L4 over a layout is sound.**  At every call budget, the VQEC semantics over the layout
at the point `N` of a selected program equals the source semantics, wherever the per-point
obligation `InFamilies` holds. -/
theorem soundL {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : GadgetsSelectL L sel μ gs vgs) (fuel : Nat) :
    ∀ {π : Mode} {bs : Binders} {δ : GExpr} {p : QParamPPMAST} {v : VProg},
      SelectsL L sel μ π bs δ p v → reservedFree p = true →
      ∀ ctx vctx, AgreeL π ctx vctx δ → InFamilies L sel N dc μ gs fuel π bs δ vctx p →
        veval (vLeafL N dc lw) vgs fuel vctx v =
          eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel ctx p := by
  induction fuel with
  | zero =>
      intro π bs δ p v h hfree ctx vctx hA hok
      unfold InFamilies at hok
      exact evalBodyL_sound _ _ _ (fun _ _ _ _ _ _ _ _ _ _ ↦ rfl) h hfree ctx vctx hA hok
  | succ fuel ih =>
      intro π bs δ p v h hfree ctx vctx hA hok
      unfold InFamilies at hok
      apply evalBodyL_sound _ _ _ ?_ h hfree ctx vctx hA hok
      intro π₁ ctx₁ vctx₁ δ₁ nm args hA₁ hadm hargs hcall
      funext s
      rcases find_selectedL hg nm with ⟨h1, h2⟩ | ⟨g, vg, h1, h2, hnm, _, hp, hf, hb⟩
      · simp only [h1, h2]
      · simp only [h1, h2, hp]
        split
        · rename_i hlen
          have hA' := agreeL_call hA₁ μ nm hadm g vg hp args hargs
          have hok' := hcall g h1 hlen
          rw [hnm] at hb
          have hctx : vctx₁.called vg args δ₁ = vctx₁.calledP g.params args δ₁ := by
            simp [VContext.called, VContext.calledP, hp]
          rw [hctx] at hA' ⊢
          exact congrFun (ih hb hf _ _ hA' hok') s
        · rfl

/-- **The whole program**, decided: a body selected globally at data base `0`, gadgets selected
by `selectGadgetsL`, and the obligation decided at the point by `famsB`. -/
theorem soundL_program {gs : PPMGadgetEnv} {vgs : List VGadget} {p : QParamPPMAST} {v : VProg}
    (hgs : selectGadgetsL L sel μ gs = some vgs)
    (hp : selectL L sel μ .global [] (.lit 0) p = some v) (hfree : reservedFree p = true)
    (env : VarEnv) (aenv : ArrEnv) (fuel : Nat)
    (hfam : famsB L sel N dc μ gs fuel .global [] (.lit 0) { env := env, aenv := aenv, base := 0 } p
      = true) :
    veval (vLeafL N dc lw) vgs fuel { env := env, aenv := aenv, base := 0 } v =
      eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p :=
  soundL (selectGadgetsL_sound gs vgs hgs) fuel (selectL_iff.mp hp) hfree _ _
    (by
      have h := agree_start env aenv
      exact ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩)
    (famsB_sound L sel N dc hfam)

end Sound

/-! ## §7. The layout at a point: well-formedness, placed = global, blocks, bases -/

/-- Contiguous from wire `s`: each family starts where the previous one ended and is nonempty. -/
def PLayout.Contig : Nat → PLayout → Prop
  | _, [] => True
  | s, nf :: rest => nf.lo = s ∧ nf.lo < nf.hi ∧ PLayout.Contig nf.hi rest

def PLayout.contigB : Nat → PLayout → Bool
  | _, [] => true
  | s, nf :: rest => decide (nf.lo = s ∧ nf.lo < nf.hi) && PLayout.contigB nf.hi rest

theorem PLayout.contigB_sound : ∀ (s : Nat) (N : PLayout), PLayout.contigB s N = true →
    PLayout.Contig s N
  | _, [], _ => trivial
  | s, nf :: rest, h => by
      simp only [PLayout.contigB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, PLayout.contigB_sound nf.hi rest h.2⟩

/-- **Well-formed at a point**: nonempty, contiguous from wire `0` with nonempty and hence
disjoint ranges, distinct names, `k > 0`. -/
def PLayout.WF (N : PLayout) : Prop :=
  N ≠ [] ∧ PLayout.Contig 0 N ∧ (N.map PFam.fam).Nodup ∧ ∀ nf ∈ N, 0 < nf.k

def PLayout.wfB (N : PLayout) : Bool :=
  !N.isEmpty && PLayout.contigB 0 N && decide (N.map PFam.fam).Nodup && N.all (fun nf ↦ 0 < nf.k)

theorem PLayout.wfB_sound {N : PLayout} (h : N.wfB = true) : N.WF := by
  simp only [PLayout.wfB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hne, hc⟩, hnd⟩, hk⟩ := h
  exact ⟨hne, PLayout.contigB_sound 0 N hc, hnd, fun nf hm ↦ by simpa using hk nf hm⟩

/-- A symbolic layout is well-formed at a parameter point when its value there is. -/
def FamLayout.WFAt (L : FamLayout) (env : VarEnv) (aenv : ArrEnv) : Prop := (L.at env aenv).WF

theorem PLayout.contig_le {s : Nat} {N : PLayout} (h : PLayout.Contig s N) :
    ∀ nf ∈ N, s ≤ nf.lo := by
  induction N generalizing s with
  | nil => intro _ hm; simp at hm
  | cons x rest ih =>
      obtain ⟨hlo, hlt, hc⟩ := h
      intro nf hm
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have := ih hc nf hm; omega

/-- **Disjointness**: on a contiguous layout one wire lies in at most one family. -/
theorem PLayout.contig_unique {s : Nat} {N : PLayout} (h : PLayout.Contig s N) {a b : PFam}
    {w : Nat} (ha : a ∈ N) (hb : b ∈ N) (ha1 : a.lo ≤ w) (ha2 : w < a.hi) (hb1 : b.lo ≤ w)
    (hb2 : w < b.hi) : a = b := by
  induction N generalizing s with
  | nil => simp at ha
  | cons x rest ih =>
      obtain ⟨_, _, hc⟩ := h
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · have := PLayout.contig_le hc b hb'; omega
      · have := PLayout.contig_le hc a ha'; omega
      · exact ih hc ha' hb'

/-- The global map's family at a point: the first family, in layout order, holding the wire. -/
def PLayout.selectN (N : PLayout) (w : Nat) : Option PFam :=
  N.find? fun nf ↦ decide (nf.lo ≤ w ∧ w < nf.hi)

/-- Family `nf`'s map: `w ↦ (F, (w ∸ LO)/k, (w ∸ LO) mod k)`. -/
def PFam.addr (nf : PFam) (w : Nat) : String × Nat × Nat :=
  (nf.fam, (w - nf.lo) / nf.k, (w - nf.lo) % nf.k)

def PLayout.globalAddr (N : PLayout) (w : Nat) : Option (String × Nat × Nat) :=
  (N.selectN w).map (·.addr w)

def PLayout.placedAddr (N : PLayout) (F : String) (w : Nat) : Option (String × Nat × Nat) :=
  (N.lookup F).map (·.addr w)

theorem PLayout.lookup_mem {N : PLayout} {F : String} {nf : PFam} (h : N.lookup F = some nf) :
    nf ∈ N ∧ nf.fam = F := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

theorem PLayout.selectN_eq {s : Nat} {N : PLayout} (hc : PLayout.Contig s N) {nf : PFam}
    (hm : nf ∈ N) {w : Nat} (h1 : nf.lo ≤ w) (h2 : w < nf.hi) : N.selectN w = some nf := by
  unfold PLayout.selectN
  cases hf : N.find? (fun nf ↦ decide (nf.lo ≤ w ∧ w < nf.hi)) with
  | none =>
      have := List.find?_eq_none.mp hf nf hm
      simp [h1, h2] at this
  | some x =>
      have hx := List.find?_some hf
      have hxm := List.mem_of_find?_eq_some hf
      simp only [decide_eq_true_eq] at hx
      rw [PLayout.contig_unique hc hxm hm hx.1 hx.2 h1 h2]

/-- **Placed = global.**  On a contiguous layout, family `F`'s own map agrees with the global map
on every wire `F` holds. -/
theorem placed_eq_global {s : Nat} {N : PLayout} (hc : PLayout.Contig s N) {F : String}
    {nf : PFam} (hF : N.lookup F = some nf) {w : Nat} (h1 : nf.lo ≤ w) (h2 : w < nf.hi) :
    N.placedAddr F w = N.globalAddr w := by
  simp [PLayout.placedAddr, PLayout.globalAddr, hF,
    PLayout.selectN_eq hc (PLayout.lookup_mem hF).1 h1 h2]

/-- The footprint form: if every site satisfies `δ + fp ⊆ [LO_F, HI_F)`, the placed map equals
the global map on every wire the gadget touches. -/
theorem placed_eq_global_footprint {N : PLayout} (hN : N.WF) {F : String} {nf : PFam}
    (hF : N.lookup F = some nf) (sites : List Nat) (fp : List Nat)
    (hsite : ∀ δ ∈ sites, ∀ e ∈ fp, nf.lo ≤ δ + e ∧ δ + e < nf.hi) :
    ∀ δ ∈ sites, ∀ e ∈ fp, N.placedAddr F (δ + e) = N.globalAddr (δ + e) := by
  intro δ hδ e he
  obtain ⟨h1, h2⟩ := hsite δ hδ e he
  exact placed_eq_global hN.2.1 hF h1 h2

/-- **The selected operand is the global map's value** wherever the point check passes on a
data wire: whatever family the compiler chose (placed or global), the address it denotes is the
one the global map gives at the point. -/
theorem operand_is_global {N : PLayout} {dc : Nat} (hN : N.WF) {vctx : VContext} {fr : FamRange}
    {δ : GExpr} {f : PFactorS} (hq : f.reg = .q) (hok : factorOK N dc vctx fr (.add δ f.qubit))
    (hd : vctx.eval (.add δ f.qubit) < dc) :
    famOperand fr δ f = .data ⟨fr.fam, .div (localW (.add δ f.qubit) fr.lo) (.lit fr.k),
        .mod (localW (.add δ f.qubit) fr.lo) (.lit fr.k), f.kind, 0⟩ ∧
      N.globalAddr (vctx.eval (.add δ f.qubit)) =
        some (fr.fam, vctx.eval (.div (localW (.add δ f.qubit) fr.lo) (.lit fr.k)),
          vctx.eval (.mod (localW (.add δ f.qubit) fr.lo) (.lit fr.k))) := by
  obtain ⟨nf, hlook, hk, hlo, hin⟩ := hok
  obtain ⟨h1, h2⟩ := hin hd
  obtain ⟨hm, hfam⟩ := PLayout.lookup_mem hlook
  refine ⟨by simp only [famOperand, hq], ?_⟩
  have e1 : vctx.eval (.div (localW (.add δ f.qubit) fr.lo) (.lit fr.k)) =
      (vctx.eval (.add δ f.qubit) - nf.lo) / nf.k := by
    show vctx.eval (localW (.add δ f.qubit) fr.lo) / fr.k = _
    rw [eval_localW, ← hlo, hk]
  have e2 : vctx.eval (.mod (localW (.add δ f.qubit) fr.lo) (.lit fr.k)) =
      (vctx.eval (.add δ f.qubit) - nf.lo) % nf.k := by
    show vctx.eval (localW (.add δ f.qubit) fr.lo) % fr.k = _
    rw [eval_localW, ← hlo, hk]
  rw [PLayout.globalAddr, PLayout.selectN_eq hN.2.1 hm h1 h2, e1, e2]
  simp [PFam.addr, hfam]

/-- A family's block count, `⌈(HI − LO)/k⌉` (`Code_layout.blocks`). -/
def PFam.blocks (nf : PFam) : Nat := (nf.hi - nf.lo + nf.k - 1) / nf.k

/-- **The block index is in range**: `(w ∸ LO)/k < ⌈(HI − LO)/k⌉` for `LO ≤ w < HI`. -/
theorem block_lt {k lo hi w : Nat} (hk : 0 < k) (h1 : lo ≤ w) (h2 : w < hi) :
    (w - lo) / k < (hi - lo + k - 1) / k := by
  have hm : hi - lo + k - 1 = (hi - lo - 1) + k := by omega
  rw [hm, Nat.add_div_right _ hk]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

theorem PFam.block_lt_blocks {nf : PFam} (hk : 0 < nf.k) {w : Nat} (h1 : nf.lo ≤ w)
    (h2 : w < nf.hi) : (w - nf.lo) / nf.k < nf.blocks :=
  block_lt hk h1 h2

/-- The logical base of each family, accumulated in layout order: `placeFrom b N w` is
`b_i + (w − LO_i)` for the first family `i` holding `w`, `b_i = b + Σ_{j<i} (HI_j − LO_j)`. -/
def PLayout.placeFrom : Nat → PLayout → Nat → Option Nat
  | _, [], _ => none
  | b, nf :: rest, w =>
      if nf.lo ≤ w ∧ w < nf.hi then some (b + (w - nf.lo))
      else PLayout.placeFrom (b + (nf.hi - nf.lo)) rest w

def PLayout.placeL (N : PLayout) (w : Nat) : Option Nat := PLayout.placeFrom 0 N w

theorem PLayout.placeFrom_eq {s : Nat} {N : PLayout} (h : PLayout.Contig s N) {nf : PFam}
    {w : Nat} (hm : nf ∈ N) (h1 : nf.lo ≤ w) (h2 : w < nf.hi) :
    PLayout.placeFrom s N w = some w := by
  induction N generalizing s with
  | nil => simp at hm
  | cons x rest ih =>
      obtain ⟨hlo, hlt, hc⟩ := h
      simp only [PLayout.placeFrom]
      split
      · rename_i hx; congr 1; omega
      · rename_i hx
        rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd ⟨h1, h2⟩ hx
        · have hb : s + (x.hi - x.lo) = x.hi := by omega
          rw [hb]
          exact ih hc hm

/-- **The placement is the identity on the families' wires**: family `i` starts at
`Σ_{j<i} (HI_j − LO_j) = LO_i`. -/
theorem placeL_eq {N : PLayout} (hN : N.WF) {nf : PFam} (hm : nf ∈ N) {w : Nat}
    (h1 : nf.lo ≤ w) (h2 : w < nf.hi) : N.placeL w = some w :=
  PLayout.placeFrom_eq hN.2.1 hm h1 h2

/-- The physical base of family `i`: `Σ_{j<i} blocks_j · n_j`, `n_j` the physical qubits per
block of family `j`'s code. -/
def PLayout.physBase (n : String → Nat) (N : PLayout) (i : Nat) : Nat :=
  ((N.take i).map fun nf ↦ nf.blocks * n nf.fam).sum

theorem PLayout.physBase_succ (n : String → Nat) : ∀ (N : PLayout) (i : Nat) (hi : i < N.length),
    N.physBase n (i + 1) = N.physBase n i + N[i].blocks * n N[i].fam
  | [], i, hi => by simp at hi
  | x :: rest, 0, _ => by simp [PLayout.physBase]
  | x :: rest, i + 1, hi => by
      have ih := PLayout.physBase_succ n rest i (by simpa using hi)
      simp only [PLayout.physBase, List.take_succ_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp [Nat.add_assoc]

/-- **A block lies in its family's physical range**: block `b = (w ∸ LO)/k` of family `i`
occupies `[base_i + b·n_i, base_i + (b+1)·n_i) ⊆ [base_i, base_{i+1})`. -/
theorem phys_block_in_family (n : String → Nat) {N : PLayout} {i : Nat} (hi : i < N.length)
    (hk : 0 < N[i].k) {w : Nat} (h1 : N[i].lo ≤ w) (h2 : w < N[i].hi) :
    N.physBase n i + (w - N[i].lo) / N[i].k * n N[i].fam + n N[i].fam ≤ N.physBase n (i + 1) := by
  rw [PLayout.physBase_succ n N i hi, Nat.add_assoc]
  apply Nat.add_le_add_left
  have hb := PFam.block_lt_blocks hk h1 h2
  calc (w - N[i].lo) / N[i].k * n N[i].fam + n N[i].fam
      = ((w - N[i].lo) / N[i].k + 1) * n N[i].fam := by rw [Nat.succ_mul]
    _ ≤ N[i].blocks * n N[i].fam := Nat.mul_le_mul_right _ hb

/-! ## §8. The single-family pass is an instance -/

/-- The one family `fam` over the data register `[0, dataCapacity)`. -/
def singleLayout (fam : String) (k dc : Nat) : FamLayout := [⟨fam, k, .lit 0, .lit dc⟩]

def singlePoint (fam : String) (k dc : Nat) : PLayout := [⟨fam, k, 0, dc⟩]

def singleModes (fam : String) : String → Mode := fun _ ↦ .placed fam

theorem famOperand_single (fam : String) (k dc : Nat) (δ : GExpr) (f : PFactorS) :
    famOperand ⟨fam, k, .lit 0, .lit dc⟩ δ f = operand fam k δ f := by
  obtain ⟨q, kind, reg⟩ := f
  cases reg <;> rfl

theorem operandsL_single {fam : String} {k dc : Nat} {sel : Chooser} {π : Mode} {bs : Binders}
    {δ : GExpr} (hπ : ∀ w, famOf (singleLayout fam k dc) sel π bs w =
    some ⟨fam, k, .lit 0, .lit dc⟩) : ∀ ps : List PFactorS,
      operandsL (singleLayout fam k dc) sel π bs δ ps = some (ps.map (operand fam k δ))
  | [] => rfl
  | f :: ps => by
      have ih := operandsL_single (δ := δ) hπ ps
      have hf : operandL (singleLayout fam k dc) sel π bs δ f = some (operand fam k δ f) := by
        unfold operandL
        cases hr : f.reg with
        | q => simp only [hπ, Option.map_some, famOperand_single]
        | anc => simp [operand, hr]
      simp only [operandsL] at ih ⊢
      simp [List.mapM_cons, hf, ih]

/-- Selection in a unit whose every factor maps to the one family, and whose every call is
admitted, is the single-family `select`. -/
theorem select_single {fam : String} {k dc : Nat} {sel : Chooser} {μ : String → Mode}
    {π : Mode}
    (hπ : ∀ bs w, famOf (singleLayout fam k dc) sel π bs w = some ⟨fam, k, .lit 0, .lit dc⟩)
    (hadm : ∀ δ g, callAdm μ π δ g = true) :
    ∀ (p : QParamPPMAST) (bs : Binders) (δ : GExpr),
      selectL (singleLayout fam k dc) sel μ π bs δ p = select fam k δ p := by
  intro p
  induction p with
  | app a b iha ihb => intro bs δ; simp [selectL, select, iha, ihb]
  | forRange v lo hi b ih => intro bs δ; simp [selectL, select, ih]
  | forRangeDown v hi b ih => intro bs δ; simp [selectL, select, ih]
  | ite pr a b iha ihb => intro bs δ; simp [selectL, select, iha, ihb]
  | cond s b ih =>
      intro bs δ
      cases b with
      | frameP ps => simp [selectL, select, operandsL_single (hπ bs) ps]
      | _ => exact congrArg (Option.map (VProg.guard s)) (ih bs δ)
  | embed e b ih => intro bs δ; simp [selectL, select, ih]
  | call g args m => intro bs δ; simp [selectL, select, hadm]
  | measP ps d => intro bs δ; simp [selectL, select, operandsL_single (hπ bs) ps]
  | frameP ps => intro bs δ; simp [selectL, select, operandsL_single (hπ bs) ps]
  | ppmRot ng ps exp magic al ah cl ch =>
      intro bs δ; simp [selectL, select, operandsL_single (hπ bs) ps]
  | nop | prepMagic _ _ | gate _ | rot _ | meas _ _ | frameC _ | parityC _ _ _ _ _ =>
      intro _ _; rfl
  -- both refused by `selectL` and `select` alike (their wildcards)
  | prepAutoCcz _ | condNot _ _ _ => intro _ _; rfl
  | forRangeH _ _ _ _ _ => intro _ _; rfl

theorem famOf_single_placed (fam : String) (k dc : Nat) (sel : Chooser) (bs : Binders)
    (w : GExpr) :
    famOf (singleLayout fam k dc) sel (.placed fam) bs w = some ⟨fam, k, .lit 0, .lit dc⟩ := by
  simp [famOf, FamLayout.lookup, singleLayout]

theorem famOf_single_global (fam : String) (k dc : Nat) (bs : Binders) (w : GExpr) :
    famOf (singleLayout fam k dc) (fun _ _ ↦ some fam) .global bs w =
      some ⟨fam, k, .lit 0, .lit dc⟩ := by
  simp [famOf, FamLayout.lookup, singleLayout]

/-- **`Selects` is the single-family `SelectsL`**, in a placed unit. -/
theorem selects_iff_single (fam : String) (k dc : Nat) (sel : Chooser) (bs : Binders)
    {δ : GExpr} {p : QParamPPMAST} {v : VProg} :
    Selects fam k δ p v ↔
      SelectsL (singleLayout fam k dc) sel (singleModes fam) (.placed fam) bs δ p v := by
  rw [← select_iff, ← selectL_iff,
    select_single (famOf_single_placed fam k dc sel) (fun _ _ ↦ by simp [callAdm, singleModes])]

/-- …and in the program body, with the compiler choosing the one family for every wire. -/
theorem selects_iff_single_global (fam : String) (k dc : Nat) (bs : Binders)
    {δ : GExpr} {p : QParamPPMAST} {v : VProg} :
    Selects fam k δ p v ↔
      SelectsL (singleLayout fam k dc) (fun _ _ ↦ some fam) (singleModes fam) .global bs δ p v := by
  rw [← select_iff, ← selectL_iff,
    select_single (famOf_single_global fam k dc) (fun _ _ ↦ by simp [callAdm, singleModes])]

theorem gadgetsSelectL_single {fam : String} {k dc : Nat} (sel : Chooser) {gs : PPMGadgetEnv}
    {vgs : List VGadget} (hg : GadgetsSelect fam k gs vgs) :
    GadgetsSelectL (singleLayout fam k dc) sel (singleModes fam) gs vgs := by
  induction hg with
  | nil => exact .nil
  | cons hr _ ih =>
      obtain ⟨hn, hp, hf, hb⟩ := hr
      exact .cons ⟨hn, hp, hf, (selects_iff_single fam k dc sel []).mp hb⟩ ih

/-! ### The two leaf semantics agree on the one family -/

def Operand.inFam (fam : String) : Operand → Prop
  | .data f => f.lfam = fam
  | .port _ _ => True

def VLeaf.inFam (fam : String) : VLeaf → Prop
  | .measure ops _ | .frame ops | .condFrame _ ops => ∀ o ∈ ops, o.inFam fam
  | .rotate _ ops _ _ _ _ _ _ => ∀ o ∈ ops, o.inFam fam
  | .prepare _ _ => True
  | _ => False

def VProg.inFam (fam : String) : VProg → Prop
  | .skip => True
  | .leaf l => l.inFam fam
  | .seq a b => VProg.inFam fam a ∧ VProg.inFam fam b
  | .forRange _ _ _ b => VProg.inFam fam b
  | .forDown _ _ b => VProg.inFam fam b
  | .ite _ a b => VProg.inFam fam a ∧ VProg.inFam fam b
  | .guard _ b => VProg.inFam fam b
  | .call _ _ _ => True

theorem operand_inFam (fam : String) (k : Nat) (δ : GExpr) (f : PFactorS) :
    (operand fam k δ f).inFam fam := by
  unfold operand
  split <;> simp [Operand.inFam]

theorem ops_inFam (fam : String) (k : Nat) (δ : GExpr) (ps : List PFactorS) :
    ∀ o ∈ ps.map (operand fam k δ), o.inFam fam := by
  intro o ho
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp ho
  exact operand_inFam fam k δ f

theorem selects_inFam {fam : String} {k : Nat} {δ : GExpr} {p : QParamPPMAST} {v : VProg}
    (h : Selects fam k δ p v) : v.inFam fam := by
  induction h with
  | nop => trivial
  | app _ _ iha ihb => exact ⟨iha, ihb⟩
  | forRange _ _ ih => exact ih
  | forRangeDown _ _ ih => exact ih
  | ite _ _ iha ihb => exact ⟨iha, ihb⟩
  | condFrame => exact ops_inFam _ _ _ _
  | cond _ _ ih => exact ih
  | embed _ ih => exact ih
  | call => trivial
  | measP => exact ops_inFam _ _ _ _
  | frameP => exact ops_inFam _ _ _ _
  | prepMagic => trivial
  | ppmRot => exact ops_inFam _ _ _ _

theorem gadgets_inFam {fam : String} {k : Nat} {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : GadgetsSelect fam k gs vgs) : ∀ vg ∈ vgs, vg.body.inFam fam := by
  induction hg with
  | nil => intro _ h; simp at h
  | cons hr _ ih =>
      intro vg hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact selects_inFam hr.2.2.2
      · exact ih vg hm

section Single

variable {fam : String} {k dc lw : Nat}

theorem vWordL_single (ctx : VContext) (o : Operand) (h : o.inFam fam) :
    vWordL (singlePoint fam k dc) dc lw ctx o = vWord dc lw k ctx o := by
  cases o with
  | data f =>
      simp only [Operand.inFam] at h
      simp only [vWordL, vWord, PLayout.lookup, singlePoint, List.find?, h, beq_self_eq_true,
        Nat.zero_add]
      by_cases h1 : ctx.eval f.patch * k + ctx.eval f.logical < lw <;>
        by_cases h2 : ctx.eval f.patch * k + ctx.eval f.logical < dc <;> simp [h1, h2]
  | port e kind => rfl

theorem vWordsL_single (ctx : VContext) :
    ∀ ops : List Operand, (∀ o ∈ ops, o.inFam fam) →
      vWordsL (singlePoint fam k dc) dc lw ctx ops = vWords dc lw k ctx ops
  | [], _ => rfl
  | o :: ops, h => by
      have ih := vWordsL_single ctx ops (fun x hx ↦ h x (List.mem_cons_of_mem o hx))
      simp only [vWordsL, vWords] at ih ⊢
      simp only [List.mapM_cons, vWordL_single ctx o (h o (List.mem_cons.mpr (Or.inl rfl))), ih]

theorem vLeafL_single (ctx : VContext) (l : VLeaf) (h : l.inFam fam) :
    vLeafL (singlePoint fam k dc) dc lw ctx l = vLeaf dc lw k ctx l := by
  funext s
  cases l with
  | measure ops dst => simp only [vLeafL, vLeaf, vWordsL_single ctx ops h]; rfl
  | frame ops => simp only [vLeafL, vLeaf, vFrameL, vFrame, vWordsL_single ctx ops h]; rfl
  | condFrame site ops => simp only [vLeafL, vLeaf, vFrameL, vFrame, vWordsL_single ctx ops h]; rfl
  | rotate ng ops exp _ _ _ _ _ => simp only [vLeafL, vLeaf, vWordsL_single ctx ops h]; rfl
  | prepare sp slot => rfl
  | readout _ _ _ => exact False.elim h
  | fused _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim h
  | fusedH _ _ _ _ _ => exact False.elim h
  | hadamard _ _ _ => exact False.elim h
  | fusedPair _ _ _ _ _ _ _ => exact False.elim h
  | ccz _ _ _ _ _ => exact False.elim h
  | toffoli _ _ _ _ _ _ _ _ _ => exact False.elim h

theorem vevalBody_single (cb : VCallAlgebra (Density lw)) :
    ∀ (v : VProg) (ctx : VContext), v.inFam fam →
      vevalBody (vLeafL (singlePoint fam k dc) dc lw) cb ctx v =
        vevalBody (vLeaf dc lw k) cb ctx v := by
  intro v
  induction v with
  | skip => intro _ _; rfl
  | leaf l => intro ctx h; funext s; exact congrFun (vLeafL_single ctx l h) s
  | seq a b iha ihb =>
      intro ctx h; funext s; simp only [vevalBody, iha ctx h.1, ihb ctx h.2]
  | forRange v lo hi b ih =>
      intro ctx h; funext s; simp only [vevalBody]
      congr 1; funext i; exact ih _ h
  | forDown v hi b ih =>
      intro ctx h; funext s; simp only [vevalBody]
      congr 1; funext i; exact ih _ h
  | ite p a b iha ihb =>
      intro ctx h; funext s; simp only [vevalBody, iha ctx h.1, ihb ctx h.2]
  | guard site b ih => intro ctx h; funext s; simp only [vevalBody, ih ctx h]
  | call g args base => intro _ _; rfl

theorem veval_single {vgs : List VGadget} (hvgs : ∀ vg ∈ vgs, vg.body.inFam fam) :
    ∀ (fuel : Nat) (ctx : VContext) (v : VProg), v.inFam fam →
      veval (vLeafL (singlePoint fam k dc) dc lw) vgs fuel ctx v =
      veval (vLeaf dc lw k) vgs fuel ctx v
  | 0, ctx, v, hv => vevalBody_single _ v ctx hv
  | fuel + 1, ctx, v, hv => by
      simp only [veval]
      rw [vevalBody_single _ v ctx hv]
      congr 1
      funext caller name args base s
      cases hvg : vgs.find? (fun g ↦ g.name == name) with
      | none => rfl
      | some vg =>
          dsimp only
          by_cases hl : vg.params.length = args.length
          · rw [ite_eq_left hl, ite_eq_left hl]
            exact congrFun (veval_single hvgs fuel _ _ (hvgs vg (List.mem_of_find?_eq_some hvg))) s
          · rw [ite_eq_right hl, ite_eq_right hl]

end Single

/-- In the one family every point check passes. -/
theorem inFamBody_single (fam : String) (k dc : Nat) (sel : Chooser)
    (callOK : VContext → String → List GExpr → GExpr → Prop)
    (hcall : ∀ vctx g args δ, callOK vctx g args δ) :
    ∀ (p : QParamPPMAST) (bs : Binders) (δ : GExpr) (vctx : VContext),
      InFamBody (singleLayout fam k dc) sel (singlePoint fam k dc) dc callOK (.placed fam)
        bs δ vctx p := by
  intro p
  induction p with
  | app a b iha ihb => intro bs δ vctx; exact And.intro (iha bs δ vctx) (ihb bs δ vctx)
  | forRange v lo hi b ih => intro bs δ vctx i _; exact ih _ _ _
  | forRangeDown v hi b ih => intro bs δ vctx i _; exact ih _ _ _
  | ite pr a b iha ihb =>
      intro bs δ vctx; simp only [InFamBody]
      split
      · exact iha bs δ vctx
      · exact ihb bs δ vctx
  | cond s b ih => intro bs δ vctx; exact ih bs δ vctx
  | condNot s b ih => intro bs δ vctx; exact ih bs δ vctx
  | embed e b ih => intro bs δ vctx; exact ih bs _ vctx
  | call g args m => intro bs δ vctx; exact hcall _ _ _ _
  | measP ps d | frameP ps | ppmRot _ ps _ _ _ _ _ _ =>
      intro bs δ vctx f _ _ fr hfr
      rw [famOf_single_placed] at hfr
      cases hfr
      exact ⟨⟨fam, k, 0, dc⟩, by simp [PLayout.lookup, singlePoint], rfl,
        by simp [VContext.eval, NExpr.eval], fun hd ↦ ⟨Nat.zero_le _, hd⟩⟩
  | nop | prepMagic _ _ | gate _ | rot _ | meas _ _ | frameC _ | parityC _ _ _ _ _
  | prepAutoCcz _ =>
      intro _ _ _; trivial
  | forRangeH _ _ _ _ _ => intro _ _ _; trivial

theorem inFam_single (fam : String) (k dc : Nat) (sel : Chooser) (gs : PPMGadgetEnv) :
    ∀ (n : Nat) (p : QParamPPMAST) (bs : Binders) (δ : GExpr) (vctx : VContext),
      InFamilies (singleLayout fam k dc) sel (singlePoint fam k dc) dc (singleModes fam) gs n
        (.placed fam) bs δ vctx p := by
  intro n
  induction n with
  | zero =>
      intro p bs δ vctx
      exact inFamBody_single fam k dc sel
        (InFamCall (singleLayout fam k dc) sel (singlePoint fam k dc) dc (singleModes fam) gs 0)
        (fun _ _ _ _ ↦ trivial) p bs δ vctx
  | succ n ihn =>
      intro p bs δ vctx
      exact inFamBody_single fam k dc sel
        (InFamCall (singleLayout fam k dc) sel (singlePoint fam k dc) dc (singleModes fam) gs
        (n + 1)) (fun _ _ _ _ pg _ _ ↦ ihn pg.body [] _ _) p bs δ vctx

/-! ## §9. A two-family instance, checked at a point

`Hot = [0, n)` and `Cold = [n, n + m)`, one logical qubit per block; the gadget `read` measures
its data wire `0` and is placed in `Cold`.  Called at offset `n` the point check passes; called
unshifted, its wire `0` is in `Hot` and the check refuses the placed map. -/

namespace TwoFamily

def layout : FamLayout :=
  [⟨"Hot", 1, .lit 0, .var "n"⟩, ⟨"Cold", 1, .var "n", .add (.var "n") (.var "m")⟩]

def modes : String → Mode := fun g ↦ if g = "read" then .placed "Cold" else .global

def read : PPMGadget := ⟨"read", [], .measP [⟨.lit 0, .z, .q⟩] ⟨.lit 0, .c⟩⟩

def env : VarEnv := [("n", 2), ("m", 3)]

def point : PLayout := layout.at env []

def shifted : QParamPPMAST := .embed (.var "n") (.call "read" [] MapExpr.idM)

def unshifted : QParamPPMAST := .call "read" [] MapExpr.idM

theorem point_wf : point.wfB = true := by decide

theorem shifted_selects :
    selectL layout (fun _ _ ↦ some "Hot") modes .global [] (.lit 0) shifted =
      some (.call "read" [] (.add (.lit 0) (.var "n"))) := by decide

theorem shifted_checks :
    famsB layout (fun _ _ ↦ some "Hot") point 5 modes [read] 1 .global [] (.lit 0)
      { env := env, aenv := [], base := 0 } shifted = true := by decide

theorem unshifted_refused :
    famsB layout (fun _ _ ↦ some "Hot") point 5 modes [read] 1 .global [] (.lit 0)
      { env := env, aenv := [], base := 0 } unshifted = false := by decide

end TwoFamily

end FormalRV.Compile.Passes.Select

open FormalRV.Compile.Passes.Select in
#verify_clean selectL_iff
open FormalRV.Compile.Passes.Select in
#verify_clean famsB_sound
open FormalRV.Compile.Passes.Select in
#verify_clean soundL
open FormalRV.Compile.Passes.Select in
#verify_clean soundL_program
open FormalRV.Compile.Passes.Select in
#verify_clean placed_eq_global
open FormalRV.Compile.Passes.Select in
#verify_clean placed_eq_global_footprint
open FormalRV.Compile.Passes.Select in
#verify_clean operand_is_global
open FormalRV.Compile.Passes.Select in
#verify_clean block_lt
open FormalRV.Compile.Passes.Select in
#verify_clean placeL_eq
open FormalRV.Compile.Passes.Select in
#verify_clean phys_block_in_family
open FormalRV.Compile.Passes.Select in
#verify_clean PLayout.wfB_sound
open FormalRV.Compile.Passes.Select in
#verify_clean selects_iff_single
open FormalRV.Compile.Passes.Select in
#verify_clean selects_iff_single_global
open FormalRV.Compile.Passes.Select in
open FormalRV.Compile.Passes.Select in
#verify_clean TwoFamily.shifted_checks
open FormalRV.Compile.Passes.Select in
#verify_clean TwoFamily.unshifted_refused
