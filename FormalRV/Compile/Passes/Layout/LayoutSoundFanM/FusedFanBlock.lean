import FormalRV.Compile.Passes.Layout.LayoutSoundFusedM

/-!
# The fused fan-out block simulates the loop

`simK_fan_all`: the block simulates the loop `fanV` for a mask that selects at least one trip, by
the core of the fused gate over the parents `all` (`simK_fusedCore_all`). The loop's trips and the
block's operands are given as literals (`litFactor`, `fanTargets`, `fanPorts`, `fanRecs`,
`fanAllTargets`); the locality law (`Model.Local.check_comm_logical`) gives the commutation of the
extra checks (`comm_of_local`), and `Encoding.logical` on one-factor targets their codespace
(`fix_of_members`).
-/

set_option autoImplicit false

/-! ## §3. The fused fan-out block simulates the loop -/

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (VProg VLeaf Operand VContext vWordL vWordsL vLeafL PLayout
  PFam FusedGate phiF phiO phiL vevalBody VCallAlgebra)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.FanOut
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
  {dc lw k : Nat} {π π₁ π₂ : Protocol} {ck : String → Nat}

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width)))
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

/-! ## The loop, its trips and the block's operands -/

/-- A factor at a context, its block and logical index as literals. -/
def litFactor (ctx : VContext) (f : LFactor) : LFactor :=
  { f with patch := .lit (ctx.eval f.patch), logical := .lit (ctx.eval f.logical) }

/-- The targets of the selected trips, in trip order. -/
def fanTargets (vctx : VContext) (v : String) (lo hi : IdxExpr) (g : GPred) (t : LFactor) :
    LTarget :=
  (fanTrips vctx v lo hi g).map fun i ↦ litFactor (tripCtx vctx v lo i) t

/-- The ports of the selected trips' patterns. -/
def fanPorts (vctx : VContext) (v : String) (lo hi : IdxExpr) (g : GPred) (ports : List IdxExpr) :
    List IdxExpr :=
  (fanTrips vctx v lo hi g).flatMap fun i ↦
    ports.map fun a ↦ IdxExpr.lit ((tripCtx vctx v lo i).eval a)

/-- The record cells of the selected trips' patterns. -/
def fanRecs (vctx : VContext) (v : String) (lo hi : IdxExpr) (g : GPred) (recs : List CSite) :
    List CSite :=
  (fanTrips vctx v lo hi g).flatMap fun i ↦
    recs.map fun r ↦ ({ r with idx := IdxExpr.lit ((tripCtx vctx v lo i).eval r.idx) } : CSite)

theorem vWordL_lit (vctx ctx : VContext) (f : LFactor) :
    vWordL N dc lw vctx (.data (litFactor ctx f)) = vWordL N dc lw ctx (.data f) := rfl

theorem opsFree_lit (ctx : Nat → VContext) (t : LFactor) :
    ∀ l : List Nat, opsFree ((l.map fun i ↦ litFactor (ctx i) t).map Operand.data) = true
  | [] => rfl
  | i :: l => by
      have ih := opsFree_lit ctx t l
      simp only [List.map_cons, opsFree, Bool.and_eq_true]
      exact ⟨⟨rfl, rfl⟩, ih⟩

theorem vWordsL_lit (vctx : VContext) (ctx : Nat → VContext) (t : LFactor) (wire : Nat → Nat) :
    ∀ l : List Nat, (∀ i ∈ l, vWordL N dc lw (ctx i) (.data t) = some (t.lkind, wire i)) →
      vWordsL N dc lw vctx ((l.map fun i ↦ litFactor (ctx i) t).map Operand.data) =
        some (l.map fun i ↦ (t.lkind, wire i))
  | [], _ => rfl
  | i :: l, h => by
      have ih := vWordsL_lit vctx ctx t wire l (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
      have h0 := h i (List.mem_cons_self ..)
      simp only [vWordsL] at ih ⊢
      simp only [List.map_cons, List.mapM_cons, vWordL_lit, h0, ih]
      rfl

/-- The targets of every trip of the range, selected or not: the blocks the printed extraction
covers. -/
def fanAllTargets (vctx : VContext) (v : String) (lo hi : IdxExpr) (t : LFactor) : LTarget :=
  (List.range (vctx.eval hi - vctx.eval lo)).map fun i ↦ litFactor (tripCtx vctx v lo i) t

theorem parentBlocks_target_subset (env : Env) {l₁ l₂ : LTarget} (h : l₁ ⊆ l₂) :
    parentBlocks (env.target l₁) ⊆ parentBlocks (env.target l₂) := by
  intro b hb
  simp only [parentBlocks, List.mem_eraseDups, Env.target, List.map_map] at hb ⊢
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  exact List.mem_map.mpr ⟨f, h hf, rfl⟩

/-- **`hloc` from locality**: a check of a block of `all` commutes with the logical of `t`, whose
blocks are among `all`'s: inside `t` by the stabilizer laws, outside by `Model.Local`. -/
theorem comm_of_local (hM : M.Laws) (L : M.Local) {t all : List GroundFactor}
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} (hP : M.logical t = some P)
    (hsub : parentBlocks t ⊆ parentBlocks all) (hvalid : ∀ a ∈ parentBlocks all, a ∈ L.valid) :
    ∀ S ∈ (parentBlocks all).flatMap M.checks, S * P = P * S := by
  intro S hS
  obtain ⟨b, hb, hSb⟩ := List.mem_flatMap.mp hS
  by_cases hbt : b ∈ parentBlocks t
  · exact hM.check_commutes t P hP S (List.mem_flatMap.mpr ⟨b, hbt, hSb⟩)
  · exact L.check_comm_logical hSb hP hbt (hvalid b hb) (fun a ha ↦ hvalid a (hsub ha))

/-- **`hfixAll` from the encoding**: the checks of every block of `all` fix the code image, when
each member is on a wire of the layout and its logical is represented (`Encoding.logical` on the
one-factor target). -/
theorem fix_of_members (all : List GroundFactor)
    (hmem : ∀ f ∈ all, (∃ w, groundWord N dc lw k f = some w) ∧
      ∃ P, M.logical [f] = some P) :
    ∀ S ∈ (parentBlocks all).flatMap M.checks, S * E.V = E.V := by
  intro S hS
  obtain ⟨b, hb, hSb⟩ := List.mem_flatMap.mp hS
  rw [parentBlocks, List.mem_eraseDups] at hb
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  obtain ⟨⟨w, hw⟩, P, hP⟩ := hmem f hf
  exact (E.logical [f] [w] P (by simp [groundWords, hw]) hP).2 S
    (by simp [parentBlocks, List.eraseDups_cons, hSb])

/-- The selected targets' blocks are among the range's. -/
theorem fan_sub (vctx : VContext) (env : Env) (x : IdxExpr) (v : String) (lo hi : IdxExpr)
    (g : GPred) (t : LFactor) :
    parentBlocks (env.target (ancillaFactor x .x :: fanTargets vctx v lo hi g t)) ⊆
      parentBlocks (env.target (ancillaFactor x .x :: fanAllTargets vctx v lo hi t)) :=
  parentBlocks_target_subset env (List.cons_subset_cons _
    (List.map_subset _ fun _ hx ↦ (List.mem_filter.mp hx).1))


/-- **A-Fan is sound**: the lattice-surgery CNOT from `c` onto the product of the selected targets
simulates the loop of ppmc's `CX(c, t(v))` it replaces, for a mask that selects at least one trip.
The loop's `3k` injections run into `64^k` branches, each `64⁻ᵏ · G (view R) G†` with
`G = Π₊(Z_c) + Π₋(Z_c) ∏ X_t` (`Fusion.fan_revProd`); the block's eight outcome branches are
corrected to the same `G` by its frames (`simK_fusedCore_all`).

The hypotheses: the control is a `Z` factor whose index does not move with the trip (`hcv`), the
target an `X` factor; each selected trip's two records per injection are apart (`hdist`); the
loop's source obligations hold (`hok`: at every selected trip the control and the target are on
different wires, and the ports fit); the block's printed-program obligations hold (`hq`). -/
theorem simK_fan_all (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env}
    (hA : Agrees fams vctx env) (Γ : LState) {v : String} {lo hi : IdxExpr} {g : GPred}
    {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hfree : opsFree [.data c] = true)
    (hkind : c.lkind = .z ∧ t.lkind = .x)
    (hsel : fanTrips vctx v lo hi g ≠ [])
    (hcv : ∀ i, (tripCtx vctx v lo i).eval c.patch = vctx.eval c.patch ∧
      (tripCtx vctx v lo i).eval c.logical = vctx.eval c.logical)
    (hdist : ∀ i ∈ fanTrips vctx v lo hi g,
      ¬ (r₁.reg = r₀.reg ∧
          (tripCtx vctx v lo i).eval r₁.idx = (tripCtx vctx v lo i).eval r₀.idx) ∧
      ¬ (r₃.reg = r₂.reg ∧
          (tripCtx vctx v lo i).eval r₃.idx = (tripCtx vctx v lo i).eval r₂.idx) ∧
      ¬ (r₅.reg = r₄.reg ∧
          (tripCtx vctx v lo i).eval r₅.idx = (tripCtx vctx v lo i).eval r₄.idx))
    (hwidth₁ : ∀ env : Env, env.eval width₁ =
      π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : env.eval width₂ =
      π₂.rounds * cksum ck (parentBlocks
        (env.target (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t))))
    (L : M.Local)
    (hvalid : ∀ a ∈ parentBlocks (env.target (ancillaFactor Γ.cur.logical .x ::
      fanAllTargets vctx v lo hi t)), a ∈ L.valid)
    (hmem : ∀ f ∈ env.target (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t),
      (∃ w, groundWord N dc lw k f = some w) ∧ ∃ P, M.logical [f] = some P)
    (hw0 : 0 < w)
    (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK N dc lw callOK vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
    (hq : QOK M qcallOK env (fusedBlockFanM π₁ π₂ c (fanTargets vctx v lo hi g t)
      (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t) Γ.cur Γ.blk
      width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ
      (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (fanPorts vctx v lo hi g [a₀, a₁, a₂])
        (fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅]))
      (vevalBody (vLeafL N dc lw) vcall vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
      (runBody M qcall env (fusedBlockFanM π₁ π₂ c (fanTargets vctx v lo hi g t)
        (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t) Γ.cur Γ.blk
        width₁ reserve₁ width₂ reserve₂ w)) K := by
  have hfixAll := fix_of_members E _ hmem
  have hloc : ∀ P, M.logical (env.target (ancillaFactor Γ.cur.logical .x ::
      fanTargets vctx v lo hi g t)) = some P →
      ∀ S ∈ (parentBlocks (env.target (ancillaFactor Γ.cur.logical .x ::
        fanAllTargets vctx v lo hi t))).flatMap M.checks, S * P = P * S :=
    fun P hP ↦ comm_of_local hM L hP (fan_sub vctx env Γ.cur.logical v lo hi g t) hvalid
  obtain ⟨hkc, hkt⟩ := hkind
  /- §1. The trips. -/
  set ctx : Nat → VContext := tripCtx vctx v lo with hctx
  set trips : List Nat := fanTrips vctx v lo hi g with htrips
  have htrip : ∀ i ∈ trips, i < vctx.eval hi - vctx.eval lo ∧
      g.eval (ctx i).scope (ctx i).aenv = true := fun i hi' ↦ by
    have h := List.mem_filter.mp hi'
    exact ⟨List.mem_range.mp h.1, h.2⟩
  have hok' : ∀ i, i < vctx.eval hi - vctx.eval lo → LeavesOK N dc lw callOK (ctx i)
      (.ite g (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) .skip) := hok
  have hokT : ∀ i ∈ trips, LeavesOK N dc lw callOK (ctx i)
      (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) := fun i hi' ↦ by
    obtain ⟨hlt, hg⟩ := htrip i hi'
    have h : (if g.eval (ctx i).scope (ctx i).aenv then
        LeavesOK N dc lw callOK (ctx i) (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
        else LeavesOK N dc lw callOK (ctx i) .skip) := hok' i hlt
    rw [ite_eq_left hg] at h
    exact h
  /- §2. The control: one wire at every trip. -/
  have hcw : ∀ i, dataWire N (ctx i) c = dataWire N vctx c := fun i ↦ by
    simp only [dataWire, (hcv i).1, (hcv i).2]
  have hcword : ∀ i, vWordL N dc lw (ctx i) (.data c) = vWordL N dc lw vctx (.data c) := fun i ↦ by
    simp only [vWordL, (hcv i).1, (hcv i).2]
  have hfacts : ∀ i ∈ trips,
      vWordL N dc lw vctx (.data c) = some (c.lkind, dataWire N vctx c) ∧
      dataWire N vctx c < lw ∧ dataWire N vctx c < dc ∧
      vWordL N dc lw (ctx i) (.data t) = some (t.lkind, dataWire N (ctx i) t) ∧
      dataWire N (ctx i) t < lw ∧ dataWire N (ctx i) t < dc ∧
      dataWire N vctx c ≠ dataWire N (ctx i) t ∧
      dc + (ctx i).eval a₀ + 1 ≤ lw ∧ dc + (ctx i).eval a₁ + 1 ≤ lw ∧
      dc + (ctx i).eval a₂ + 1 ≤ lw := fun i hi' ↦ by
    obtain ⟨⟨wc, wt, hwords, hne⟩, h₀, h₁, h₂⟩ := hokT i hi'
    obtain ⟨hvc, hvt⟩ := vWords_pair hwords
    obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvc
    obtain ⟨hwt, htl, htd⟩ := vWord_data hvt
    subst hwc hwt
    rw [hcw i] at hcl hcd hne
    rw [hcword i, hcw i] at hvc
    exact ⟨hvc, hcl, hcd, hvt, htl, htd, hne, h₀, h₁, h₂⟩
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ hsel
  obtain ⟨hvc, hcl, hcd, -⟩ := hfacts i₀ hi₀
  set yc : Fin lw := ⟨dataWire N vctx c, hcl⟩ with hyc
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  have hA_prod : product lw [(c.lkind, dataWire N vctx c)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  /- §3. The targets: `X` on a data wire off the control's, one per trip. -/
  set tw : Nat → Word := fun i ↦ (t.lkind, dataWire N (ctx i) t) with htw
  set Bw : Nat → Density lw := fun i ↦ product lw [tw i] with hBw
  set tws : List Word := trips.map tw with htws
  have hX : ∀ i ∈ trips, ∃ y : Fin lw, y.val = dataWire N (ctx i) t ∧ y ≠ yc ∧
      Bw i = wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix := fun i hi' ↦ by
    obtain ⟨-, -, -, -, htl, -, hne, -⟩ := hfacts i hi'
    refine ⟨⟨dataWire N (ctx i) t, htl⟩, rfl, fun h ↦ hne (congrArg Fin.val h).symm, ?_⟩
    show product lw [(t.lkind, dataWire N (ctx i) t)] = _
    rw [hkt]
    exact Fusion.product_port .x ⟨dataWire N (ctx i) t, htl⟩
  have hBA : ∀ i ∈ trips, Bw i * A = A * Bw i := fun i hi' ↦ by
    obtain ⟨y, -, hy, hB⟩ := hX i hi'
    rw [hB]
    exact WireView.wireOp_comm hy _ _
  have hBsq1 : ∀ i ∈ trips, Bw i * Bw i = 1 := fun i hi' ↦ by
    obtain ⟨y, -, -, hB⟩ := hX i hi'
    rw [hB]
    exact Fusion.wireOp_pauliX_sq y
  have hBh1 : ∀ i ∈ trips, (Bw i)ᴴ = Bw i := fun i hi' ↦ by
    obtain ⟨y, -, -, hB⟩ := hX i hi'
    rw [hB]
    exact Fusion.wireOp_pauliX_herm y
  have hBB : ∀ i ∈ trips, ∀ j ∈ trips, Bw i * Bw j = Bw j * Bw i := fun i hi' j hj' ↦ by
    obtain ⟨y, -, -, hB⟩ := hX i hi'
    obtain ⟨y', -, -, hB'⟩ := hX j hj'
    rw [hB, hB']
    by_cases h : y = y'
    · rw [h]
    · exact WireView.wireOp_comm h _ _
  have hprod : product lw tws = (trips.map Bw).prod := by
    rw [Fusion.product_map, htws, List.map_map]
    rfl
  have hmem : ∀ {P : Density lw → Prop}, (∀ i ∈ trips, P (Bw i)) → ∀ a ∈ trips.map Bw, P a :=
    fun h a ha ↦ by
      obtain ⟨i, hi', rfl⟩ := List.mem_map.mp ha
      exact h i hi'
  have hcomm : ∀ a ∈ trips.map Bw, ∀ b ∈ trips.map Bw, a * b = b * a := fun a ha b hb ↦ by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hb
    exact hBB i hi' j hj'
  have hBsq : product lw tws * product lw tws = 1 := by
    rw [hprod]
    exact Fusion.prod_sq_of_commute _ (hmem hBsq1) hcomm
  have hBh : (product lw tws)ᴴ = product lw tws := by
    rw [hprod]
    exact Fusion.prod_conjTranspose_of_commute _ (hmem hBh1) hcomm
  have hdw : Fusion.DataWords dc lw tws := fun x hx ↦ by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, -, -, -, htl, htd, -⟩ := hfacts i hi'
    exact ⟨htd, htl⟩
  have hyct : ∀ x ∈ tws, x.2 ≠ yc.val := fun x hx ↦ by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, -, -, -, -, -, hne, -⟩ := hfacts i hi'
    exact fun h ↦ hne h.symm
  have hvts : vWordsL N dc lw vctx ((fanTargets vctx v lo hi g t).map Operand.data) = some tws :=
    vWordsL_lit vctx ctx t (fun i ↦ dataWire N (ctx i) t) trips
      (fun i hi' ↦ (hfacts i hi').2.2.2.1)
  have hts : ∀ f ∈ fanTargets vctx v lo hi g t, f.lfam ∈ fams := fun f hf ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
    exact ht
  have hfree' : opsFree (.data c :: (fanTargets vctx v lo hi g t).map Operand.data) = true := by
    simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree ⊢
    exact ⟨hfree, opsFree_lit ctx t trips⟩
  have hmir' : ∀ x ∈ fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅], x.reg ∉ Γ.mirror := by
    intro x hx hm
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := List.all_eq_true.mp hmir r hr
    simp [hm] at this
  /- §4. Each selected trip is the `CX` pattern's steps, in the trip's context. -/
  set steps : List Fusion.PStep :=
    Fusion.cxSteps (phiF N lw c) (phiF N lw t) a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ with hsteps
  set body : Nat → FormalRV.QParamPPM.Instrument.Step (Density lw) := fun i ↦
    vevalBody (vLeafL N dc lw) vcall (ctx i)
      (.ite g (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) .skip) with hbody
  have hbody_sel : ∀ i, g.eval (ctx i).scope (ctx i).aenv = true →
      body i = Select.runBase dc lw 1 (ctx i) (Fusion.stepsLeaves steps) := fun i hg ↦ by
    funext s
    show (if g.eval (ctx i).scope (ctx i).aenv then
      vevalBody (vLeafL N dc lw) vcall (ctx i)
        (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) s
      else vevalBody (vLeafL N dc lw) vcall (ctx i) .skip s) = _
    rw [ite_eq_left hg, leafL_run, hsteps, ← Fusion.fusedLeaves_cx]
    rfl
  have hbody_skip : ∀ i, g.eval (ctx i).scope (ctx i).aenv = false →
      body i = FormalRV.QParamPPM.Instrument.pureStep := fun i hg ↦ by
    funext s
    show (if g.eval (ctx i).scope (ctx i).aenv then
      vevalBody (vLeafL N dc lw) vcall (ctx i)
        (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) s
      else vevalBody (vLeafL N dc lw) vcall (ctx i) .skip s) = _
    rw [ite_eq_right (by simp [hg])]
    rfl
  have hrun : vevalBody (vLeafL N dc lw) vcall vctx
      (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) =
      FormalRV.QParamPPM.Instrument.runIndices body trips := by
    have e : vevalBody (vLeafL N dc lw) vcall vctx
        (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) =
        FormalRV.QParamPPM.Instrument.runIndices body
          (List.range (vctx.eval hi - vctx.eval lo)) := funext fun s ↦ rfl
    rw [e, Fusion.runIndices_filter body
      (fun i ↦ g.eval (ctx i).scope (ctx i).aenv) hbody_skip]
    rfl
  have hstepOK : ∀ i ∈ trips, ∀ st ∈ steps, st.OK dc lw 1 (ctx i) := fun i hi' st hst ↦ by
    obtain ⟨-, -, hcd', hvt, htl, htd, -, h₀, h₁, h₂⟩ := hfacts i hi'
    have hvci : vWordL N dc lw (ctx i) (.data c) = some (c.lkind, dataWire N vctx c) := by
      rw [hcword i]; exact hvc
    obtain ⟨hd01, hd23, hd45⟩ := hdist i hi'
    have hABi : product lw [(c.lkind, dataWire N vctx c)] * Bw i *
        (product lw [(c.lkind, dataWire N vctx c)] * Bw i) = 1 := by
      rw [hA_prod, Matrix.mul_assoc, ← Matrix.mul_assoc (Bw i), hBA i hi', Matrix.mul_assoc,
        hBsq1 i hi', Matrix.mul_one, hAsq]
    have hABh : (product lw [(c.lkind, dataWire N vctx c)] * Bw i)ᴴ =
        product lw [(c.lkind, dataWire N vctx c)] * Bw i := by
      rw [hA_prod, Matrix.conjTranspose_mul, hAh, hBh1 i hi', hBA i hi']
    simp only [hsteps, Fusion.cxSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl
    · refine ⟨_, vWords_two_phi hvci hvt, fun x hx ↦ ?_, ?_, ?_, h₀, hd01⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨hcd, hcl⟩
        · exact ⟨htd, htl⟩
      · rw [Fusion.product_pair]; exact hABi
      · rw [Fusion.product_pair]; exact hABh
    · refine ⟨_, vWords_one_phi hvci, fun x hx ↦ ?_, ?_, ?_, h₁, hd23⟩
      · rw [List.mem_singleton.mp hx]; exact ⟨hcd, hcl⟩
      · rw [hA_prod]; exact hAsq
      · rw [hA_prod]; exact hAh
    · refine ⟨_, vWords_one_phi hvt, fun x hx ↦ ?_, hBsq1 i hi', hBh1 i hi', h₂, hd45⟩
      rw [List.mem_singleton.mp hx]; exact ⟨htd, htl⟩
  have hop : ∀ i ∈ trips, Fusion.stepsOp dc lw 1 (ctx i) steps =
      Fusion.eigP A + Fusion.eigM A * Bw i := fun i hi' ↦ by
    obtain ⟨-, -, -, hvt, -⟩ := hfacts i hi'
    have hvci : vWordL N dc lw (ctx i) (.data c) = some (c.lkind, dataWire N vctx c) := by
      rw [hcword i]; exact hvc
    have h := Fusion.cx_stepsOp (dc := dc) (lw := lw) (k := 1) (ctx := ctx i) a₀ a₁ a₂ r₀ r₁ r₂
      r₃ r₄ r₅ (vWord_phi_of hvci) (vWord_phi_of hvt) (by rw [hA_prod]; exact hAsq)
      (hBsq1 i hi') (by rw [hA_prod]; exact hBA i hi')
    rw [hA_prod] at h
    exact h
  have hacts1 : ∀ i ∈ trips, Fusion.Acts dc (body i) 64 (Fusion.eigP A + Fusion.eigM A * Bw i)
      (Fusion.stepsPorts dc lw (ctx i) steps) (steps.flatMap (Fusion.PStep.cells (ctx i))) :=
    fun i hi' ↦ by
      have h := Fusion.acts_steps (dc := dc) (lw := lw) (k := 1) (ctx i) steps (hstepOK i hi')
      rw [hop i hi', ← hbody_sel i (htrip i hi').2] at h
      have e : 4 ^ Fusion.injCount steps = 64 := by
        simp [hsteps, Fusion.cxSteps, Fusion.injCount, Fusion.PStep.injs]
      rw [e] at h
      exact h
  have hacts := Fusion.acts_runIndices (dc := dc) trips hacts1
  rw [Fusion.fan_revProd hAsq Bw trips hBA hBB, ← hprod] at hacts
  /- §5. The core, with `m = 8^(2k - 1)`: the block's eight branches against the loop's `64^k`. -/
  have hk : 0 < trips.length := List.length_pos_of_ne_nil hsel
  have h8m : 64 ^ trips.length = 8 * 8 ^ (2 * trips.length - 1) := by
    rw [show (64 : ℕ) = 8 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    congr 1
    omega
  refine simK_fusedCore_all E vcall qcall qcallOK hM hchecks hR₁ hR₂ hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree' (yc := yc) (tws := tws) hvc hcd hvts hdw hyct hkc hBsq hBh hwidth₁
    hwidth₂ (fan_sub vctx env Γ.cur.logical v lo hi g t) (fun _ ↦ hfixAll) hloc hw0
      (fanPorts vctx v lo hi g [a₀, a₁, a₂])
    (fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅]) hmir' (8 ^ (2 * trips.length - 1))
    (by positivity) _ ?_ hq
  intro s ω Rx hfix hsq
  obtain ⟨S, hS, hlen, hview, hrec⟩ := hacts.2 ω s Rx hfix hsq
  have hfix' := hfix.killSrcs hacts.1
  have hlA : (ω.killSrcs (trips.map fun i ↦ Fusion.stepsPorts dc lw (ctx i)
    steps).reverse.flatten).Lifts A A := (ω.killSrcs _).lifts_wireOp (hfix' yc.val yc.isLt hcd) _
  have hG : (ω.killSrcs (trips.map fun i ↦ Fusion.stepsPorts dc lw (ctx i)
    steps).reverse.flatten).Lifts (Fusion.eigP A + Fusion.eigM A * product lw tws)
      (Fusion.eigP A + Fusion.eigM A * product lw tws) :=
    (ω.killSrcs _).lifts_add (Fusion.lifts_eigP hlA)
      ((ω.killSrcs _).lifts_mul (Fusion.lifts_eigM hlA) (hfix'.lifts hdw))
  refine ⟨(trips.map fun i ↦ Fusion.stepsPorts dc lw (ctx i) steps).reverse.flatten, S,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
    obtain ⟨ops, a, ra, rb, u, hm, hya⟩ := Fusion.stepsPorts_mem (ctx i) steps y hyl
    have ha : a ∈ [a₀, a₁, a₂] := by
      simp only [hsteps, Fusion.cxSteps, List.mem_cons, List.not_mem_nil, or_false,
        Fusion.PStep.inj.injEq] at hm
      rcases hm with h | h | h
      · rw [h.2.1]; simp
      · rw [h.2.1]; simp
      · rw [h.2.1]; simp
    exact ⟨.lit ((ctx i).eval a),
      List.mem_flatMap.mpr ⟨i, hi', List.mem_map.mpr ⟨a, ha, rfl⟩⟩, by rw [hya]; rfl⟩
  · rw [hrun]; exact hS
  · rw [hlen, h8m]
  · intro s' hs'
    rw [hview s' hs', Wiring.view_smul,
      (ω.killSrcs _).lifts_conj hG ((ω.killSrcs _).lifts_conjTranspose hG), h8m]
    congr 1
    push_cast
    rfl
  · intro s' hs' reg j hj
    refine hrec s' hs' reg j (fun hcell ↦ ?_)
    obtain ⟨i, hi', hcell⟩ := List.mem_flatMap.mp hcell
    have key : ∀ r ∈ [r₀, r₁, r₂, r₃, r₄, r₅], (j, reg) = ((ctx i).eval r.idx, r.reg) → False :=
      fun r hr h ↦ hj ({ r with idx := IdxExpr.lit ((ctx i).eval r.idx) } : CSite)
        (List.mem_flatMap.mpr ⟨i, hi', List.mem_map.mpr ⟨r, hr, rfl⟩⟩)
        ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
    simp only [hsteps, Fusion.cxSteps, List.flatMap_cons, List.flatMap_nil, Fusion.PStep.cells,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcell
    rcases hcell with (h | h) | (h | h) | (h | h)
    · exact key r₀ (by simp) h
    · exact key r₁ (by simp) h
    · exact key r₂ (by simp) h
    · exact key r₃ (by simp) h
    · exact key r₄ (by simp) h
    · exact key r₅ (by simp) h

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fan_all
