import FormalRV.Compile.Passes.SingleFamily.SingleFamilyFull
import FormalRV.Compile.Passes.Validate.ValidateM

/-!
# The call algebras of the single family, fusions included

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §6 (Stage F).

`Select.vLeafL_single` and `veval_single` relate the leaf semantics over the one-family layout to
the single-family one for programs without fused or readout leaves.  This module extends them to
every leaf the family contains (`progInFam`): the fused leaves run lists of base leaves, whose
operands are the fused leaf's data factors and ports.  With `callsOK_fuel_single`, the old
`LayoutCall.callsOK_fuel` (the call algebras implement every summarised gadget) is an instance of
`LayoutM.callsOKs_fuel` at the one-family table; it is what the library theorems need.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (LTarget Prog LFactor)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.QecSemantics (Model Env run State Kernel Step)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Layout

/-! ## §1. Base leaves and the leaf lists of the fused leaves -/

/-- The base leaves of a list are in the family. -/
def _root_.FormalRV.Compile.Passes.Select.GItem.inFam (fam : String) : GItem → Prop
  | .leaf l => l.inFam fam
  | .guard _ ls => ∀ l ∈ ls, l.inFam fam

section single

variable {fam : String} {k dc lw : Nat}

theorem vBaseL_single (ctx : VContext) (l : VLeaf) (h : l.inFam fam) :
    vBaseL (singlePoint fam k dc) dc lw ctx l = vBase dc lw k ctx l := by
  funext s
  cases l with
  | measure ops dst => simp only [vBaseL, vBase, vWordsL_single ctx ops h]; try rfl
  | frame ops => simp only [vBaseL, vBase, vFrameL, vFrame, vWordsL_single ctx ops h]; try rfl
  | condFrame site ops => simp only [vBaseL, vBase, vFrameL, vFrame, vWordsL_single ctx ops h]; rfl
  | prepare sp slot => rfl
  | rotate _ _ _ _ _ _ _ _ => rfl
  | readout _ _ _ => exact False.elim h
  | fused _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim h
  | fusedH _ _ _ _ _ => exact False.elim h
  | hadamard _ _ _ => exact False.elim h
  | fusedPair _ _ _ _ _ _ _ => exact False.elim h
  | ccz _ _ _ _ _ => exact False.elim h
  | toffoli _ _ _ _ _ _ _ _ _ => exact False.elim h

theorem runBaseL_single (ctx : VContext) :
    ∀ ls : List VLeaf, (∀ l ∈ ls, l.inFam fam) →
      runBaseL (singlePoint fam k dc) dc lw ctx ls = runBase dc lw k ctx ls
  | [], _ => rfl
  | l :: ls, h => by
      have ih := runBaseL_single ctx ls (fun x hx ↦ h x (List.mem_cons_of_mem l hx))
      funext s
      simp only [runBaseL, runBase, vBaseL_single ctx l (h l (List.mem_cons_self ..)), ih]

theorem runGItemsL_single (ctx : VContext) :
    ∀ is : List GItem, (∀ i ∈ is, i.inFam fam) →
      runGItemsL (singlePoint fam k dc) dc lw ctx is = runGItems dc lw k ctx is
  | [], _ => rfl
  | .leaf l :: rest, h => by
      have ih := runGItemsL_single ctx rest (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
      have hl : l.inFam fam := h (.leaf l) (List.mem_cons_self ..)
      funext s
      simp only [runGItemsL, runGItems, vBaseL_single ctx l hl, ih]
  | .guard site ls :: rest, h => by
      have ih := runGItemsL_single ctx rest (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
      have hl : ∀ l ∈ ls, l.inFam fam := h (.guard site ls) (List.mem_cons_self ..)
      funext s
      simp only [runGItemsL, runGItems, runBaseL_single ctx ls hl, ih]

/-! ### The leaves of the patterns -/

theorem injectLeaves_inFam {ops : List Operand} (h : ∀ o ∈ ops, o.inFam fam) (a : GExpr)
    (ra rb : CSite) (u : Bool) : ∀ l ∈ injectLeaves ops a ra rb u, l.inFam fam := by
  have hp : ∀ o ∈ ops ++ [Operand.port a .z], o.inFam fam := by
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact h o ho
    · simp only [List.mem_singleton] at ho; subst ho; trivial
  have hq : ∀ o ∈ [Operand.port a .x], o.inFam fam := by
    intro o ho; simp only [List.mem_singleton] at ho; subst ho; trivial
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact hp
    · exact hq
    · exact h
    · exact h
  · split at hl
    · simp only [List.mem_singleton] at hl; subst hl; exact h
    · cases hl

theorem fusedLeaves_inFam {g : FusedGate} {c t : LFactor} (hc : c.lfam = fam) (ht : t.lfam = fam)
    (a₀ a₁ a₂ : GExpr) (r₀ r₁ r₂ r₃ r₄ r₅ : CSite) :
    ∀ l ∈ fusedLeaves g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅, l.inFam fam := by
  have hct : ∀ o ∈ [Operand.data c, Operand.data t], o.inFam fam := by
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact hc
    · exact ht
  have hc' : ∀ o ∈ [Operand.data c], o.inFam fam := by
    intro o ho; simp only [List.mem_singleton] at ho; subst ho; exact hc
  have ht' : ∀ o ∈ [Operand.data t], o.inFam fam := by
    intro o ho; simp only [List.mem_singleton] at ho; subst ho; exact ht
  intro l hl
  cases g <;> simp only [fusedLeaves, List.mem_append] at hl
  · rcases hl with hl | hl | hl
    · exact injectLeaves_inFam hct _ _ _ _ l hl
    · exact injectLeaves_inFam hc' _ _ _ _ l hl
    · exact injectLeaves_inFam ht' _ _ _ _ l hl
  · rcases hl with hl | hl | hl
    · exact injectLeaves_inFam hc' _ _ _ _ l hl
    · exact injectLeaves_inFam ht' _ _ _ _ l hl
    · exact injectLeaves_inFam hct _ _ _ _ l hl

theorem hLeavesOn_inFam {p₁ p₂ : LFactor} (h₁ : p₁.lfam = fam) (h₂ : p₂.lfam = fam) (h : Trio) :
    ∀ l ∈ hLeavesOn p₁ p₂ h, l.inFam fam := by
  have e₁ : ∀ o ∈ [Operand.data p₁], o.inFam fam := by
    intro o ho; simp only [List.mem_singleton] at ho; subst ho; exact h₁
  have e₂ : ∀ o ∈ [Operand.data p₂], o.inFam fam := by
    intro o ho; simp only [List.mem_singleton] at ho; subst ho; exact h₂
  intro l hl
  simp only [hLeavesOn, List.mem_append] at hl
  rcases hl with hl | hl | hl
  · exact injectLeaves_inFam e₁ _ _ _ _ l hl
  · exact injectLeaves_inFam e₂ _ _ _ _ l hl
  · exact injectLeaves_inFam e₁ _ _ _ _ l hl

theorem hLeaves_inFam {t : LFactor} (ht : t.lfam = fam) (h : Trio) :
    ∀ l ∈ hLeaves t h, l.inFam fam :=
  hLeavesOn_inFam ht (show t.asX.lfam = fam from ht) h

theorem fusedHLeaves_inFam {c t : LFactor} (hc : c.lfam = fam) (ht : t.lfam = fam)
    (h₁ p h₂ : Trio) : ∀ l ∈ fusedHLeaves c t h₁ p h₂, l.inFam fam := by
  intro l hl
  simp only [fusedHLeaves, List.mem_append] at hl
  rcases hl with hl | hl | hl
  · exact hLeaves_inFam ht h₁ l hl
  · exact fusedLeaves_inFam (g := .cx) (t := t.asX) hc (show t.asX.lfam = fam from ht) _ _ _ _ _ _ _ _ _ l hl
  · exact hLeaves_inFam ht h₂ l hl

theorem hadLeaves_inFam {q : LFactor} (hq : q.lfam = fam) (xFirst : Bool) (h : Trio) :
    ∀ l ∈ hadLeaves q xFirst h, l.inFam fam := by
  have hx : q.asX.lfam = fam := hq
  unfold hadLeaves
  split
  · exact hLeavesOn_inFam hx hq h
  · exact hLeavesOn_inFam hq hx h

theorem pairLeaves_inFam {c t u : LFactor} (hc : c.lfam = fam) (ht : t.lfam = fam)
    (hu : u.lfam = fam) (p : Trio) (a₃ : GExpr) (r₆ r₇ : CSite) :
    ∀ l ∈ pairLeaves c t u p a₃ r₆ r₇, l.inFam fam := by
  have e : ∀ (f : LFactor), f.lfam = fam → ∀ o ∈ [Operand.data f], o.inFam fam := by
    intro f hf o ho; simp only [List.mem_singleton] at ho; subst ho; exact hf
  have e2 : ∀ (f g : LFactor), f.lfam = fam → g.lfam = fam →
      ∀ o ∈ [Operand.data f, Operand.data g], o.inFam fam := by
    intro f g hf hg o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact hf
    · exact hg
  intro l hl
  simp only [pairLeaves, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with hl | hl | hl | hl | hl
  · exact injectLeaves_inFam (e2 c t hc ht) _ _ _ _ l hl
  · subst hl; exact e c hc
  · exact injectLeaves_inFam (e t ht) _ _ _ _ l hl
  · exact injectLeaves_inFam (e2 c u hc hu) _ _ _ _ l hl
  · exact injectLeaves_inFam (e u hu) _ _ _ _ l hl

theorem tItems_inFam {ops : List Operand} (h : ∀ o ∈ ops, o.inFam fam) (u : TUnit)
    (n : Option Quart) : ∀ i ∈ tItems ops u n, i.inFam fam := by
  intro i hi
  simp only [tItems, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl | rfl | rfl | rfl) | hi
  · trivial
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact h o ho
    · simp only [List.mem_singleton] at ho; subst ho; trivial
  · intro o ho; simp only [List.mem_singleton] at ho; subst ho; trivial
  · exact h
  · exact injectLeaves_inFam h _ _ _ _
  · cases n with
    | none => cases hi
    | some q =>
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
        exact injectLeaves_inFam h _ _ _ _ l hl

theorem cczGItems_inFam {a b c : LFactor} (ha : a.lfam = fam) (hb : b.lfam = fam)
    (hc : c.lfam = fam) (us : List TUnit) (ns : List Quart) :
    ∀ i ∈ cczGItems a b c us ns, i.inFam fam := by
  intro i hi
  simp only [cczGItems, List.mem_flatMap] at hi
  obtain ⟨p, hp, hi⟩ := hi
  have hax : ∀ o ∈ p.1, o.inFam fam := by
    have := (List.of_mem_zip hp).1
    simp only [cczAxes, List.mem_cons, List.not_mem_nil, or_false] at this
    intro o ho
    rcases this with e | e | e | e | e | e | e <;> rw [e] at ho <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho <;>
      rcases ho with rfl | rfl | rfl <;> simp [Operand.inFam, ha, hb, hc]
  exact tItems_inFam hax _ _ i hi

theorem optLeaves_inFam {ops : List Operand} (h : ∀ o ∈ ops, o.inFam fam) (u : Bool) :
    ∀ (q : Option Quart), ∀ l ∈ optLeaves ops u q, l.inFam fam
  | none, l, hl => by cases hl
  | some q, l, hl => injectLeaves_inFam h _ _ _ _ l hl

theorem toffGItems_inFam {a b t : LFactor} (ha : a.lfam = fam) (hb : b.lfam = fam)
    (ht : t.lfam = fam) (pre : Option Quart) (x₁ : Quart) (us : List TUnit) (ns : List Quart)
    (x₂ : Quart) (post : Option Quart) :
    ∀ i ∈ toffGItems a b t pre x₁ us ns x₂ post, i.inFam fam := by
  have e : ∀ o ∈ [Operand.data t], o.inFam fam := by
    intro o ho; simp only [List.mem_singleton] at ho; subst ho; exact ht
  have ex : ∀ o ∈ [Operand.data t.asX], o.inFam fam := by
    intro o ho; simp only [List.mem_singleton] at ho; subst ho; exact ht
  intro i hi
  simp only [toffGItems, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
    simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with (hl | hl) | hl
    · exact optLeaves_inFam e false pre l hl
    · exact injectLeaves_inFam ex _ _ _ _ l hl
    · subst hl; exact e
  · exact cczGItems_inFam ha hb ht us ns i hi
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hi
    rcases List.mem_append.mp hl with hl | hl
    · exact injectLeaves_inFam ex _ _ _ _ l hl
    · exact optLeaves_inFam e false post l hl

/-! ## §2. The leaf semantics over the one family, fusions included -/

theorem vLeafL_singleF (ctx : VContext) (l : VLeaf) (h : leafInFam fam l) :
    vLeafL (singlePoint fam k dc) dc lw ctx l = vLeaf dc lw k ctx l := by
  cases l with
  | measure ops dst => exact vLeafL_single ctx _ h
  | frame ops => exact vLeafL_single ctx _ h
  | condFrame site ops => exact vLeafL_single ctx _ h
  | rotate ng ops exp magic al ah cl ch => exact vLeafL_single ctx _ h
  | prepare sp slot => exact vLeafL_single ctx _ (by trivial)
  | readout e kind dst =>
      funext s
      have hp : ∀ o ∈ [Operand.port e kind], o.inFam fam := by simp [Operand.inFam]
      simp only [vLeafL, vLeaf, vWordsL_single ctx _ hp]
      try rfl
  | fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      funext s
      simp only [vLeafL, vLeaf]
      rw [runBaseL_single ctx _ (fusedLeaves_inFam h.1 h.2 _ _ _ _ _ _ _ _ _)]
  | fusedH c t h₁ p h₂ =>
      funext s
      simp only [vLeafL, vLeaf]
      rw [runBaseL_single ctx _ (fusedHLeaves_inFam h.1 h.2 _ _ _)]
  | hadamard q xFirst h₁ =>
      funext s
      simp only [vLeafL, vLeaf]
      rw [runBaseL_single ctx _ (hadLeaves_inFam h _ _)]
  | fusedPair c t u p a₃ r₆ r₇ =>
      funext s
      simp only [vLeafL, vLeaf]
      rw [runBaseL_single ctx _ (pairLeaves_inFam h.1 h.2.1 h.2.2 _ _ _ _)]
  | ccz a b c us ns =>
      funext s
      simp only [vLeafL, vLeaf]
      rw [runGItemsL_single ctx _ (cczGItems_inFam h.1 h.2.1 h.2.2 _ _)]
  | toffoli a b t pre x₁ us ns x₂ post =>
      funext s
      simp only [vLeafL, vLeaf]
      rw [runGItemsL_single ctx _ (toffGItems_inFam h.1 h.2.1 h.2.2 _ _ _ _ _ _)]

theorem vevalBody_singleF (cb : VCallAlgebra (Density lw)) :
    ∀ (v : VProg) (ctx : VContext), progInFam fam v →
      vevalBody (vLeafL (singlePoint fam k dc) dc lw) cb ctx v =
        vevalBody (vLeaf dc lw k) cb ctx v := by
  intro v
  induction v with
  | skip => intro _ _; rfl
  | leaf l => intro ctx h; funext s; exact congrFun (vLeafL_singleF ctx l h) s
  | seq a b iha ihb =>
      intro ctx h; funext s; simp only [vevalBody, iha ctx h.1, ihb ctx h.2]
  | forRange v lo hi b ih =>
      intro ctx h; funext s; simp only [vevalBody]
      congr 1; funext i; exact ih _ h
  | forDown v hi b ih =>
      intro ctx h; funext s; simp only [vevalBody]
      congr 1; funext i; exact ih _ h
  | ite p a b iha ihb =>
      intro ctx h; funext s
      simp only [vevalBody]
      split
      · rename_i hp; exact congrFun (iha ctx (h.1 _ _ hp)) s
      · rename_i hp; exact congrFun (ihb ctx (h.2 _ _ (by simpa using hp))) s
  | guard site b ih => intro ctx h; funext s; simp only [vevalBody, ih ctx h]
  | call g args base => intro _ _; rfl

theorem veval_singleF {vgs : List VGadget}
    (hvgs : ∀ (name : String) (vg : VGadget), vgs.find? (fun g ↦ g.name == name) = some vg →
      progInFam fam vg.body) :
    ∀ (fuel : Nat) (ctx : VContext) (v : VProg), progInFam fam v →
      veval (vLeafL (singlePoint fam k dc) dc lw) vgs fuel ctx v = veval (vLeaf dc lw k) vgs fuel ctx v
  | 0, ctx, v, hv => vevalBody_singleF _ v ctx hv
  | fuel + 1, ctx, v, hv => by
      simp only [veval]
      rw [vevalBody_singleF _ v ctx hv]
      congr 1
      funext caller name args base s
      cases hvg : vgs.find? (fun g ↦ g.name == name) with
      | none => rfl
      | some vg =>
          dsimp only
          by_cases hl : vg.params.length = args.length
          · rw [if_pos hl, if_pos hl]
            exact congrFun (veval_singleF hvgs fuel _ _ (hvgs name vg hvg)) s
          · rw [if_neg hl, if_neg hl]

theorem vcallAlg_singleF {vgs : List VGadget}
    (hvgs : ∀ (name : String) (vg : VGadget), vgs.find? (fun g ↦ g.name == name) = some vg →
      progInFam fam vg.body) (n : Nat) :
    vcallAlg (N := singlePoint fam k dc) (dc := dc) (lw := lw) vgs n =
      Layout.vcallAlg (dc := dc) (lw := lw) (k := k) vgs n := by
  cases n with
  | zero => rfl
  | succ n =>
      funext caller name args base s
      simp only [vcallAlg, Layout.vcallAlg]
      cases hvg : vgs.find? (fun g ↦ g.name == name) with
      | none => rfl
      | some vg =>
          dsimp only
          by_cases hl : vg.params.length = args.length
          · rw [if_pos hl, if_pos hl]
            exact congrFun (veval_singleF hvgs n _ _ (hvgs name vg hvg)) s
          · rw [if_neg hl, if_neg hl]

/-! ## §3. The calls over the one family -/

variable {width : Nat} {M : Model (Fin (2 ^ width))} {π : Protocol} {n : Nat}
  {sums : String → Option GSum}

/-- A kernel simulation over the one-family encoding is one over the single-family encoding. -/
theorem simK_single (E : Layout.Encoding M fam dc lw k) {env : Env} {Γ Γ' : LState}
    {f f' : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))} (hf : f' = f)
    (h : SimK (Encoding.ofSingle E) env Γ Γ' f' g K) : Layout.SimK E env Γ Γ' f g K := by
  subst hf
  refine ⟨h.1, fun s t hr ↦ ?_⟩
  obtain ⟨S', hS, hsim⟩ := h.2 s t ((rel_single E).mpr hr)
  exact ⟨S', hS, sim_single E hsim⟩

/-- **The call algebras of the two semantics implement every summarised gadget** (`LayoutCall.callsOK_fuel`), from
the family-table theorem at the one-family table.  Every gadget of the library has a summary (the
library theorems check that), so that its body lies in the family. -/
theorem callsOK_fuel_single (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = n)
    (hR : 0 < π.rounds) (hk : 0 < k) (E : Layout.Encoding M fam dc lw k)
    {R : String → List String} {P : VarEnv} {vgs : List VGadget}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : Layout.GadgetsLaid fam π n sums R vgs qgs)
    (hall : ∀ vg ∈ vgs, ∃ sg, sums vg.name = some sg) (hclosed : VClosed R vgs)
    (hRg : ∀ g, ∀ x ∈ R g, reserved x = false ∧ x ≠ rvDatabase) :
    ∀ m, Layout.CallsOK E (Layout.vcallAlg (dc := dc) (lw := lw) (k := k) vgs m) (qcallAlg M qgs m) R P
      (Layout.CallOK dc lw k P vgs m) (QCallOK M qgs m) (sums := sums) (fam := fam) m := by
  intro m
  have hfamg : ∀ (name : String) (vg : VGadget), vgs.find? (fun g ↦ g.name == name) = some vg →
      progInFam fam vg.body := by
    intro name vg hvg
    have hm := List.mem_of_find?_eq_some hvg
    have hnm : vg.name = name := by simpa using List.find?_some hvg
    obtain ⟨sg, hsg⟩ := hall vg hm
    rw [hnm] at hsg
    obtain ⟨vg', qg, hv', -, -, -, ⟨q, hlays, -⟩, -⟩ := hlaid name sg hsg
    have : vg' = vg := Option.some.inj (hv'.symm.trans hvg)
    subst this
    exact lays_inFamF hlays
  have hnew := callsOKs_fuel (fams := [fam]) (πm := ProtocolM.single π) (ck := fun _ ↦ n) hM hchecks hR hk
    (Encoding.ofSingle E) (P := P) (gadgetsLaid_single hlaid) hclosed hRg m
  intro g sg hsg Γ args δ hlen hargs hδ hmir
  have h := hnew g sg hsg Γ args δ hlen hargs hδ hmir
  intro vctx env hA hvis hglob hbind hok hq hF hC
  have hok' : LeavesOK (singlePoint fam k dc) dc lw (CallOKs sums (singlePoint fam k dc) dc lw P vgs m)
      vctx (.call g args δ) := callOKs_single hlaid m vctx g args δ hok
  obtain ⟨K, hK⟩ := h vctx env (agrees_single hA) hvis hglob hbind hok' hq
    (fcallOK_single hlaid M _ m g sg hsg env _) hF hC
  refine ⟨K, simK_single E ?_ hK⟩
  rw [vcallAlg_singleF hfamg m]
  rfl

end single

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean cczGItems_inFam
open FormalRV.Compile.Passes.LayoutM in
#verify_clean toffGItems_inFam
open FormalRV.Compile.Passes.LayoutM in
#verify_clean vLeafL_singleF
open FormalRV.Compile.Passes.LayoutM in
#verify_clean veval_singleF
open FormalRV.Compile.Passes.LayoutM in
#verify_clean vcallAlg_singleF
open FormalRV.Compile.Passes.LayoutM in
#verify_clean callsOK_fuel_single
