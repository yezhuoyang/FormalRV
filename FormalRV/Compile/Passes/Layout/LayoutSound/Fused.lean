import FormalRV.Compile.Passes.Layout.LayoutSound.FusedCore

/-!
# L5 soundness: the fused gate rules

`simK_fused` (the lattice-surgery gate simulates ppmc's seventeen-leaf pattern), `simK_fusedH` (the
lattice-surgery `CZ` simulates `H_t CX(c, t) H_t`), `simK_had` (the `H` gadget simulates ppmc's `H`)
and `simK_fusedPair` (the lattice-surgery CNOT from `c` onto `X_t X_u`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords vLeaf vFrame FusedGate Trio
  toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}
variable (E : Encoding M fam dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

set_option maxHeartbeats 4000000 in
/-- **A-Fused is sound**: the lattice-surgery gate simulates ppmc's seventeen-leaf pattern. -/
theorem simK_fused (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {g : FusedGate} {c t : LFactor} {a₀ a₁ a₂ : IdxExpr}
    {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat} (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam = fam) (ht : t.lfam = fam)
    (hfree : opsFree [.data c, .data t, .port a₀ .z, .port a₁ .z, .port a₂ .z] = true)
    (hrec : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ srcFree r.idx) = true)
    (hdist : (sdistinct r₀ r₁ && sdistinct r₂ r₃ && sdistinct r₄ r₅) = true)
    (hports : (pdistinct a₀ a₁ && pdistinct a₀ a₂ && pdistinct a₁ a₂) = true)
    (hkind : c.lkind = .z ∧ t.lkind = (match g with | .cx => .x | .cz => .z))
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
      ((parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])).length * nchecks))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
      ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t])).length * nchecks))
    (hw0 : 0 < w)
    (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)))
    (hq : QOK M qcallOK env (fusedBlock π c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFused π reserve₁ reserve₂ w [a₀, a₁, a₂] [r₀, r₁, r₂, r₃, r₄, r₅])
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)))
      (runBody M qcall env (fusedBlock π c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
  obtain ⟨⟨wc, wt, hwords, hne⟩, ha₀, ha₁, ha₂⟩ := hok
  obtain ⟨hvc, hvt⟩ := vWords_pair hwords
  obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvc
  obtain ⟨hwt, htl, htd⟩ := vWord_data hvt
  subst hwc hwt
  have hfree₂ : opsFree [.data c, .data t] = true := by
    simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree ⊢
    exact ⟨hfree.1, hfree.2.1⟩
  simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree
  obtain ⟨-, -, hf₀, hf₁, hf₂⟩ := hfree
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hrec
  obtain ⟨hs₀, hs₁, hs₂, hs₃, hs₄, hs₅⟩ := hrec
  simp only [Bool.and_eq_true] at hdist hports
  obtain ⟨⟨hd01, hd23⟩, hd45⟩ := hdist
  obtain ⟨⟨hp01, hp02⟩, hp12⟩ := hports
  obtain ⟨hkc, hkt⟩ := hkind
  have hmir' : ∀ x ∈ [r₀, r₁, r₂, r₃, r₄, r₅], x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  set yc : Fin lw := ⟨vctx.eval c.patch * k + vctx.eval c.logical, hcl⟩ with hyc
  set yt : Fin lw := ⟨vctx.eval t.patch * k + vctx.eval t.logical, htl⟩ with hyt
  have hyct : yt ≠ yc := fun h ↦ hne (by have := congrArg Fin.val h; exact this.symm)
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  have hA_prod : product lw [(c.lkind, vctx.eval c.patch * k + vctx.eval c.logical)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  obtain ⟨U, hBU, hBsq, hBh⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      product lw [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)] = wireOp lw yt U ∧
      wireOp lw yt U * wireOp lw yt U = 1 ∧ (wireOp lw yt U)ᴴ = wireOp lw yt U := by
    cases g
    · refine ⟨(FormalRV.BQCode.Pauli.X).toMatrix, ?_, Fusion.wireOp_pauliX_sq yt,
        Fusion.wireOp_pauliX_herm yt⟩
      rw [show t.lkind = .x from hkt]; exact Fusion.product_port .x yt
    · refine ⟨(FormalRV.BQCode.Pauli.Z).toMatrix, ?_, Fusion.wireOp_pauliZ_sq yt,
        Fusion.wireOp_pauliZ_herm yt⟩
      rw [show t.lkind = .z from hkt]; exact Fusion.product_port .z yt
  set B : Density lw := wireOp lw yt U with hBdef
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  have hAB : B * A = A * B := WireView.wireOp_comm hyct U _
  /- The source ports and records. -/
  have he₀ := hA.eval hf₀
  have he₁ := hA.eval hf₁
  have he₂ := hA.eval hf₂
  set y₀ : Fin lw := ⟨dc + vctx.eval a₀, by omega⟩ with hy₀
  set y₁ : Fin lw := ⟨dc + vctx.eval a₁, by omega⟩ with hy₁
  set y₂ : Fin lw := ⟨dc + vctx.eval a₂, by omega⟩ with hy₂
  have hy01 : y₀ ≠ y₁ := fun h ↦ pdistinct_sound env hp01 (by
    rw [he₀, he₁]; have := congrArg Fin.val h; simp only [hy₀, hy₁] at this; omega)
  have hy02 : y₀ ≠ y₂ := fun h ↦ pdistinct_sound env hp02 (by
    rw [he₀, he₂]; have := congrArg Fin.val h; simp only [hy₀, hy₂] at this; omega)
  have hy12 : y₁ ≠ y₂ := fun h ↦ pdistinct_sound env hp12 (by
    rw [he₁, he₂]; have := congrArg Fin.val h; simp only [hy₁, hy₂] at this; omega)
  have hoffA : ∀ y : Fin lw, dc ≤ y.val → OffWire lw y A := fun y hy ↦
    WireView.offWire_wireOp (fun h ↦ by have := congrArg Fin.val h; simp only [hyc] at this; omega) _
  have hoffB : ∀ y : Fin lw, dc ≤ y.val → OffWire lw y B := fun y hy ↦
    WireView.offWire_wireOp (fun h ↦ by have := congrArg Fin.val h; simp only [hyt] at this; omega) _
  have hdc₀ : dc ≤ y₀.val := by simp only [hy₀]; omega
  have hdc₁ : dc ≤ y₁.val := by simp only [hy₁]; omega
  have hdc₂ : dc ≤ y₂.val := by simp only [hy₂]; omega
  have hre₀ := hA.eval hs₀
  have hre₁ := hA.eval hs₁
  have hre₂ := hA.eval hs₂
  have hre₃ := hA.eval hs₃
  have hre₄ := hA.eval hs₄
  have hre₅ := hA.eval hs₅
  have h01r : ¬ (r₁.reg = r₀.reg ∧ vctx.eval r₁.idx = vctx.eval r₀.idx) := fun ⟨h1, h2⟩ ↦
    sdistinct_sound env hd01 (Prod.ext h1.symm (by rw [hre₀, hre₁]; exact h2.symm))
  have h23r : ¬ (r₃.reg = r₂.reg ∧ vctx.eval r₃.idx = vctx.eval r₂.idx) := fun ⟨h1, h2⟩ ↦
    sdistinct_sound env hd23 (Prod.ext h1.symm (by rw [hre₂, hre₃]; exact h2.symm))
  have h45r : ¬ (r₅.reg = r₄.reg ∧ vctx.eval r₅.idx = vctx.eval r₄.idx) := fun ⟨h1, h2⟩ ↦
    sdistinct_sound env hd45 (Prod.ext h1.symm (by rw [hre₄, hre₅]; exact h2.symm))
  set rr : Fin 6 → Nat × FormalRV.QParamPPM.CReg :=
    ![(vctx.eval r₀.idx, r₀.reg), (vctx.eval r₁.idx, r₁.reg), (vctx.eval r₂.idx, r₂.reg),
      (vctx.eval r₃.idx, r₃.reg), (vctx.eval r₄.idx, r₄.reg), (vctx.eval r₅.idx, r₅.reg)] with hrr
  have hcov : ∀ j : Fin 6, ∃ x ∈ [r₀, r₁, r₂, r₃, r₄, r₅], rr j = (env.eval x.idx, x.reg) := by
    intro j
    fin_cases j
    · exact ⟨r₀, by simp, by simp [hrr, hre₀]⟩
    · exact ⟨r₁, by simp, by simp [hrr, hre₁]⟩
    · exact ⟨r₂, by simp, by simp [hrr, hre₂]⟩
    · exact ⟨r₃, by simp, by simp [hrr, hre₃]⟩
    · exact ⟨r₄, by simp, by simp [hrr, hre₄]⟩
    · exact ⟨r₅, by simp, by simp [hrr, hre₅]⟩
  have hkeep : ∀ reg i, (∀ x ∈ [r₀, r₁, r₂, r₃, r₄, r₅], ¬ (reg = x.reg ∧ i = env.eval x.idx)) →
      ∀ j, (i, reg) ≠ rr j := by
    intro reg i hi j hj
    obtain ⟨x, hx, hxe⟩ := hcov j
    rw [hxe] at hj
    exact hi x hx ⟨(Prod.mk.inj hj).2, (Prod.mk.inj hj).1⟩
  have hys : ∀ y ∈ [y₀, y₁, y₂], ∃ a ∈ [a₀, a₁, a₂], y.val = dc + env.eval a := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨a₀, by simp, by simp only [hy₀]; rw [he₀]⟩
    · exact ⟨a₁, by simp, by simp only [hy₁]; rw [he₁]⟩
    · exact ⟨a₂, by simp, by simp only [hy₂]; rw [he₂]⟩
  have h64 : (1 / (8 * ((8 : ℕ) : ℂ)) : ℂ) = 1 / 64 := by norm_num
  have hts : ∀ f ∈ [t], f.lfam = fam := fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ht
  have htws : Fusion.DataWords dc lw [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)] :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact ⟨htd, htl⟩
  have hyct' : ∀ v ∈ [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)], v.2 ≠ yc.val :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact fun h ↦ hyct (Fin.ext h)
  refine simK_fusedCore E vcall qcall qcallOK hM hchecks hR hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree₂ (yc := yc) hvc hcd (Fusion.vWords_one hvt) htws hyct' hkc
    (by rw [hBU]; exact hBsq) (by rw [hBU]; exact hBh) hwidth₁
    hwidth₂ hw0 [a₀, a₁, a₂] [r₀, r₁, r₂, r₃, r₄, r₅] hmir' 8 (by norm_num) _ ?_ hq
  intro s ω Rx hfix hsq
  have hωc : ω.src yc = some yc := hfix yc.val yc.isLt hcd
  have hωt : ω.src yt = some yt := hfix yt.val yt.isLt htd
  rw [hBU]
  have hAd : ∀ v, ¬ ω.Live v → OffWire lw v A := fun v hv ↦
    WireView.offWire_wireOp (fun h ↦ hv (by rw [← h]; exact ⟨yc, hωc⟩)) _
  have hBd : ∀ v, ¬ ω.Live v → OffWire lw v B := fun v hv ↦
    WireView.offWire_wireOp (fun h ↦ hv (by rw [← h]; exact ⟨yt, hωt⟩)) _
  refine ⟨[y₀, y₁, y₂], ?_⟩
  cases g
  · have hrun := Fusion.runBase_three vctx [.data c, .data t] [.data c] [.data t] false true true
      a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ _ _ _ hwords (Fusion.vWords_one hvc) (Fusion.vWords_one hvt) ha₀ ha₁
      ha₂ h01r h23r h45r s
    rw [Fusion.product_pair, hA_prod, hBU] at hrun
    refine ⟨_, hys, hrun, (Fusion.injBranches_length ..).trans (by norm_num),
      fun s' hs' ↦ ?_, fun s' hs' reg i hi ↦
        Fusion.injBranches_records _ _ _ _ _ _ _ _ _ _ _ _ _ _ reg i (hkeep reg i hi) s' hs'⟩
    rw [h64]
    exact Fusion.cxBranches_view hAsq hBsq hAB hAh hBh hy01 hy02 hy12 (hoffA _ hdc₀)
      (hoffA _ hdc₁) (hoffA _ hdc₂) (hoffB _ hdc₀) (hoffB _ hdc₁) (hoffB _ hdc₂) (Fin.ext rfl)
      (Fin.ext rfl) (Fin.ext rfl) _ hAd hBd hsq s' hs'
  · have hrun := Fusion.runBase_three vctx [.data c] [.data t] [.data c, .data t] true true false
      a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ _ _ _ (Fusion.vWords_one hvc) (Fusion.vWords_one hvt) hwords ha₀ ha₁
      ha₂ h01r h23r h45r s
    rw [Fusion.product_pair, hA_prod, hBU] at hrun
    refine ⟨_, hys, hrun, (Fusion.injBranches_length ..).trans (by norm_num),
      fun s' hs' ↦ ?_, fun s' hs' reg i hi ↦
        Fusion.injBranches_records _ _ _ _ _ _ _ _ _ _ _ _ _ _ reg i (hkeep reg i hi) s' hs'⟩
    rw [h64]
    exact Fusion.czBranches_view hAsq hBsq hAB hAh hBh hy01 hy02 hy12 (hoffA _ hdc₀)
      (hoffA _ hdc₁) (hoffA _ hdc₂) (hoffB _ hdc₀) (hoffB _ hdc₁) (hoffB _ hdc₂) (Fin.ext rfl)
      (Fin.ext rfl) (Fin.ext rfl) _ hAd hBd hsq s' hs'

set_option maxHeartbeats 4000000 in
/-- **A-FusedH is sound**: the lattice-surgery `CZ` simulates ppmc's `H_t CX(c, t) H_t`. -/
theorem simK_fusedH (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {c t : LFactor} {h₁ p h₂ : Trio} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam = fam) (ht : t.lfam = fam) (hfree : opsFree [.data c, .data t] = true)
    (hpfree : (h₁.ports ++ p.ports ++ h₂.ports).all srcFree = true)
    (hrec : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ srcFree r.idx) = true)
    (hdist : [h₁, p, h₂].all (fun h ↦
      sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
    (hports : [h₁, p, h₂].all (fun h ↦
      pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
    (hkind : c.lkind = .z ∧ t.lkind = .z)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
      ((parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])).length * nchecks))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
      ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t])).length * nchecks))
    (hw0 : 0 < w)
    (hmir : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ !Γ.mirror.contains r.reg) =
      true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.fusedH c t h₁ p h₂)))
    (hq : QOK M qcallOK env (fusedBlock π c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFused π reserve₁ reserve₂ w (h₁.ports ++ p.ports ++ h₂.ports)
        (h₁.records ++ p.records ++ h₂.records))
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.fusedH c t h₁ p h₂)))
      (runBody M qcall env (fusedBlock π c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
  obtain ⟨⟨wc, wt, hwords, hne⟩, hfit⟩ := hok
  obtain ⟨hvc, hvt⟩ := vWords_pair hwords
  obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvc
  obtain ⟨hwt, htl, htd⟩ := vWord_data hvt
  subst hwc hwt
  obtain ⟨hkc, hkt⟩ := hkind
  have hmir' : ∀ x ∈ h₁.records ++ p.records ++ h₂.records, x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  set yc : Fin lw := ⟨vctx.eval c.patch * k + vctx.eval c.logical, hcl⟩ with hyc
  set yt : Fin lw := ⟨vctx.eval t.patch * k + vctx.eval t.logical, htl⟩ with hyt
  have hyct : yt ≠ yc := fun h ↦ hne (by have := congrArg Fin.val h; exact this.symm)
  have hZc : product lw [(c.lkind, vctx.eval c.patch * k + vctx.eval c.logical)] =
      wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [hkc]; exact Fusion.product_port .z yc
  have hZt : product lw [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)] =
      wireOp lw yt (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [hkt]; exact Fusion.product_port .z yt
  have hXt : product lw [((FormalRV.PPM.Prog.PKind.x), vctx.eval t.patch * k + vctx.eval t.logical)] =
      wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix := Fusion.product_port .x yt
  have hvx : vWord dc lw k vctx (.data t.asX) =
      some (.x, vctx.eval t.patch * k + vctx.eval t.logical) := by
    simp only [vWord, FormalRV.QParamQEC.Syntax.LFactor.asX]
    rw [if_pos ⟨htl, htd⟩]
  /- The trios' ports and records. -/
  have memP : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → ∀ a ∈ q.ports,
      a ∈ h₁.ports ++ p.ports ++ h₂.ports := by
    intro q hq a ha
    rcases hq with rfl | rfl | rfl <;> simp [ha]
  have memR : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → ∀ x ∈ q.records,
      x ∈ h₁.records ++ p.records ++ h₂.records := by
    intro q hq x hx
    rcases hq with rfl | rfl | rfl <;> simp [hx]
  have memT : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → q ∈ [h₁, p, h₂] := by
    intro q hq
    rcases hq with rfl | rfl | rfl <;> simp
  have hpe : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → ∀ a ∈ q.ports, env.eval a = vctx.eval a :=
    fun q hq a ha ↦ hA.eval (List.all_eq_true.mp hpfree a (memP q hq a ha))
  have hre : ∀ x ∈ h₁.records ++ p.records ++ h₂.records, env.eval x.idx = vctx.eval x.idx :=
    fun x hx ↦ hA.eval (List.all_eq_true.mp hrec x hx)
  have fits : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → Fusion.Trio.Fits dc lw vctx q := fun q hq ↦
    ⟨hfit _ (memP q hq _ (by simp [Trio.ports])), hfit _ (memP q hq _ (by simp [Trio.ports])),
      hfit _ (memP q hq _ (by simp [Trio.ports]))⟩
  have apart : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → Fusion.Trio.Apart vctx q := by
    intro q hq
    have hd := List.all_eq_true.mp hdist q (memT q hq)
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨d01, d23⟩, d45⟩ := hd
    have e : ∀ x ∈ q.records, env.eval x.idx = vctx.eval x.idx := fun x hx ↦
      hre x (memR q hq x hx)
    refine ⟨fun ⟨h1, h2⟩ ↦ sdistinct_sound env d01 (Prod.ext h1.symm ?_),
      fun ⟨h1, h2⟩ ↦ sdistinct_sound env d23 (Prod.ext h1.symm ?_),
      fun ⟨h1, h2⟩ ↦ sdistinct_sound env d45 (Prod.ext h1.symm ?_)⟩
    · rw [e _ (by simp [Trio.records]), e _ (by simp [Trio.records])]; exact h2.symm
    · rw [e _ (by simp [Trio.records]), e _ (by simp [Trio.records])]; exact h2.symm
    · rw [e _ (by simp [Trio.records]), e _ (by simp [Trio.records])]; exact h2.symm
  have sep : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ →
      dc + vctx.eval q.a₀ ≠ dc + vctx.eval q.a₁ ∧ dc + vctx.eval q.a₀ ≠ dc + vctx.eval q.a₂ ∧
        dc + vctx.eval q.a₁ ≠ dc + vctx.eval q.a₂ := by
    intro q hq
    have hd := List.all_eq_true.mp hports q (memT q hq)
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨p01, p02⟩, p12⟩ := hd
    have e : ∀ a ∈ q.ports, env.eval a = vctx.eval a := hpe q hq
    refine ⟨fun h ↦ pdistinct_sound env p01 ?_, fun h ↦ pdistinct_sound env p02 ?_,
      fun h ↦ pdistinct_sound env p12 ?_⟩ <;>
      rw [e _ (by simp [Trio.ports]), e _ (by simp [Trio.ports])] <;> omega
  have hf₁ := fits h₁ (Or.inl rfl)
  have hfp := fits p (Or.inr (Or.inl rfl))
  have hf₂ := fits h₂ (Or.inr (Or.inr rfl))
  have hs₁ := sep h₁ (Or.inl rfl)
  have hsp := sep p (Or.inr (Or.inl rfl))
  have hs₂ := sep h₂ (Or.inr (Or.inr rfl))
  set y₀ : Fin lw := ⟨dc + vctx.eval h₁.a₀, by have := hf₁.1; omega⟩ with hy₀
  set y₁ : Fin lw := ⟨dc + vctx.eval h₁.a₁, by have := hf₁.2.1; omega⟩ with hy₁
  set y₂ : Fin lw := ⟨dc + vctx.eval h₁.a₂, by have := hf₁.2.2; omega⟩ with hy₂
  set y₃ : Fin lw := ⟨dc + vctx.eval p.a₀, by have := hfp.1; omega⟩ with hy₃
  set y₄ : Fin lw := ⟨dc + vctx.eval p.a₁, by have := hfp.2.1; omega⟩ with hy₄
  set y₅ : Fin lw := ⟨dc + vctx.eval p.a₂, by have := hfp.2.2; omega⟩ with hy₅
  set y₆ : Fin lw := ⟨dc + vctx.eval h₂.a₀, by have := hf₂.1; omega⟩ with hy₆
  set y₇ : Fin lw := ⟨dc + vctx.eval h₂.a₁, by have := hf₂.2.1; omega⟩ with hy₇
  set y₈ : Fin lw := ⟨dc + vctx.eval h₂.a₂, by have := hf₂.2.2; omega⟩ with hy₈
  have hys : ∀ y ∈ [y₆, y₇, y₈, y₃, y₄, y₅, y₀, y₁, y₂],
      ∃ a ∈ h₁.ports ++ p.ports ++ h₂.ports, y.val = dc + env.eval a := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h₂.a₀, memP h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports]),
        by rw [hpe h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨h₂.a₁, memP h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports]),
        by rw [hpe h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨h₂.a₂, memP h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports]),
        by rw [hpe h₂ (Or.inr (Or.inr rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨p.a₀, memP p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports]),
        by rw [hpe p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨p.a₁, memP p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports]),
        by rw [hpe p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨p.a₂, memP p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports]),
        by rw [hpe p (Or.inr (Or.inl rfl)) _ (by simp [Trio.ports])]⟩
    · exact ⟨h₁.a₀, memP h₁ (Or.inl rfl) _ (by simp [Trio.ports]),
        by rw [hpe h₁ (Or.inl rfl) _ (by simp [Trio.ports])]⟩
    · exact ⟨h₁.a₁, memP h₁ (Or.inl rfl) _ (by simp [Trio.ports]),
        by rw [hpe h₁ (Or.inl rfl) _ (by simp [Trio.ports])]⟩
    · exact ⟨h₁.a₂, memP h₁ (Or.inl rfl) _ (by simp [Trio.ports]),
        by rw [hpe h₁ (Or.inl rfl) _ (by simp [Trio.ports])]⟩
  have hydc : ∀ y ∈ [y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈], yc ≠ y ∧ yt ≠ y := by
    intro y hy
    have hdy : dc ≤ y.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.le_add_right _ _
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp only [hyc] at this; omega,
      fun h ↦ by have := congrArg Fin.val h; simp only [hyt] at this; omega⟩
  have hbig : (1 / (8 * ((32768 : ℕ) : ℂ)) : ℂ) = 1 / 262144 := by norm_num
  have hts : ∀ f ∈ [t], f.lfam = fam := fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ht
  have htws : Fusion.DataWords dc lw [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)] :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact ⟨htd, htl⟩
  have hyct' : ∀ v ∈ [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)], v.2 ≠ yc.val :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact fun h ↦ hyct (Fin.ext h)
  refine simK_fusedCore E vcall qcall qcallOK hM hchecks hR hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree (yc := yc) hvc hcd (Fusion.vWords_one hvt) htws hyct' hkc
    (by rw [hZt]; exact Fusion.wireOp_pauliZ_sq yt) (by rw [hZt]; exact Fusion.wireOp_pauliZ_herm yt)
    hwidth₁ hwidth₂ hw0 _ _ hmir' 32768 (by norm_num) _ ?_ hq
  intro s ω Rx hfix hsq
  have hωc : ω.src yc = some yc := hfix yc.val yc.isLt hcd
  have hωt : ω.src yt = some yt := hfix yt.val yt.isLt htd
  rw [hZt]
  have hrun := Fusion.runBase_fusedH vctx c t h₁ p h₂ hvc hvt hvx hf₁ hfp hf₂
    (apart h₁ (Or.inl rfl)) (apart p (Or.inr (Or.inl rfl))) (apart h₂ (Or.inr (Or.inr rfl))) s
  rw [Fusion.product_pair, hZc, hZt, hXt] at hrun
  refine ⟨[y₆, y₇, y₈, y₃, y₄, y₅, y₀, y₁, y₂], _, hys, hrun, ?_, fun s' hs' ↦ ?_,
    fun s' hs' reg i hi ↦ ?_⟩
  · refine (Fusion.length_flatMap_const _ _ (64 * 64) (fun s₁ _ ↦ ?_)).trans ?_
    · refine (Fusion.length_flatMap_const _ _ 64 (fun s₂ _ ↦ Fusion.trioBranches_length ..)).trans ?_
      rw [Fusion.trioBranches_length]
    · rw [Fusion.trioBranches_length]
  · rw [hbig]
    exact Fusion.hcxhBranches_view hyct.symm (fun h ↦ hs₁.1 (congrArg Fin.val h))
      (fun h ↦ hs₁.2.1 (congrArg Fin.val h)) (fun h ↦ hs₁.2.2 (congrArg Fin.val h))
      (fun h ↦ hsp.1 (congrArg Fin.val h)) (fun h ↦ hsp.2.1 (congrArg Fin.val h))
      (fun h ↦ hsp.2.2 (congrArg Fin.val h)) (fun h ↦ hs₂.1 (congrArg Fin.val h))
      (fun h ↦ hs₂.2.1 (congrArg Fin.val h)) (fun h ↦ hs₂.2.2 (congrArg Fin.val h)) hydc
      (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl)
      (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) _ _ _ hωc hωt hsq s' hs'
  · have hi' : ∀ q, q = h₁ ∨ q = p ∨ q = h₂ → ∀ x ∈ q.records,
        ¬ (reg = x.reg ∧ i = vctx.eval x.idx) := fun q hq x hx h ↦
      hi x (memR q hq x hx) ⟨h.1, by rw [hre x (memR q hq x hx)]; exact h.2⟩
    obtain ⟨s₁, hs₁', hs'⟩ := List.mem_flatMap.mp hs'
    obtain ⟨s₂, hs₂', hs₃⟩ := List.mem_flatMap.mp hs'
    rw [Fusion.trioBranches_records _ _ _ _ _ _ _ h₂ _ s₂ reg i (hi' h₂ (Or.inr (Or.inr rfl))) s' hs₃,
      Fusion.trioBranches_records _ _ _ _ _ _ _ p _ s₁ reg i (hi' p (Or.inr (Or.inl rfl))) s₂ hs₂',
      Fusion.trioBranches_records _ _ _ _ _ _ _ h₁ _ s reg i (hi' h₁ (Or.inl rfl)) s₁ hs₁']


set_option maxHeartbeats 8000000 in
/-- **A-Had is sound**: the `H` gadget simulates ppmc's `H`.  The source's sixty-four branches
each clean to `1/128 · √2H (view R) √2H†` (`hadBranches_view`); the gadget's sixteen to
`1/32 · √2H (view R) √2H†` (`had_gate_density`, the ancilla dead); four equal parts of each
target branch pair with the source branches. -/
theorem simK_had (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {q : LFactor} {xFirst : Bool} {h : Trio} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ : IdxExpr)
    (hq : q.lfam = fam) (hfree : opsFree [.data q] = true)
    (hpfree : h.ports.all srcFree = true)
    (hrec : h.records.all (fun r ↦ srcFree r.idx) = true)
    (hdist : (sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
    (hports : (pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
    (hkind : q.lkind = .z)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
      ((parentBlocks (env.target [q.asX, ancillaFactor Γ.cur.logical .z])).length * nchecks))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
      ((parentBlocks (env.target [q])).length * nchecks))
    (hwidth₃ : ∀ env : Env, env.eval width₃ = π.rounds *
      ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, q.asX])).length * nchecks))
    (hw0 : 0 < w)
    (hmir : h.records.all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.hadamard q xFirst h)))
    (hqok : QOK M qcallOK env
      (hadBlock π q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)) :
    ∃ K, SimK E env Γ (Γ.afterHad π reserve₁ reserve₂ reserve₃ w h.ports h.records)
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.hadamard q xFirst h)))
      (runBody M qcall env
        (hadBlock π q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)) K := by
  /- §1. The premises. -/
  obtain ⟨⟨words, hwords⟩, hfit⟩ := hok
  obtain ⟨wq, hvq⟩ : ∃ wq, vWord dc lw k vctx (.data q) = some wq := by
    simp only [vWords, List.mapM_cons, List.mapM_nil] at hwords
    cases h' : vWord dc lw k vctx (.data q) with
    | none => simp [h'] at hwords
    | some wq => exact ⟨wq, rfl⟩
  obtain ⟨hwq, hql, hqd⟩ := vWord_data hvq
  subst hwq
  have hfree' := hfree
  simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree'
  obtain ⟨hqp, hqg⟩ := hfree'
  set yq : Fin lw := ⟨vctx.eval q.patch * k + vctx.eval q.logical, hql⟩ with hyq
  have hvx : vWord dc lw k vctx (.data q.asX) =
      some (.x, vctx.eval q.patch * k + vctx.eval q.logical) := by
    simp only [vWord, FormalRV.QParamQEC.Syntax.LFactor.asX]
    rw [if_pos ⟨hql, hqd⟩]
  have hmir' : ∀ x ∈ h.records, x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  /- §2. The data operators `Z_q`, `X_q`. -/
  set Zq : Density lw := wireOp lw yq (FormalRV.BQCode.Pauli.Z).toMatrix with hZqdef
  set Xq : Density lw := wireOp lw yq (FormalRV.BQCode.Pauli.X).toMatrix with hXqdef
  have hZq_prod : product lw [(q.lkind, vctx.eval q.patch * k + vctx.eval q.logical)] = Zq := by
    rw [hkind]; exact Fusion.product_port .z yq
  have hXq_prod : product lw [((FormalRV.PPM.Prog.PKind.x),
      vctx.eval q.patch * k + vctx.eval q.logical)] = Xq := Fusion.product_port .x yq
  have hport_q : ∀ y : Fin lw, dc ≤ y.val → yq ≠ y := fun y hy h ↦ by
    have := congrArg Fin.val h; simp only [hyq] at this; omega
  /- §3. The source ports and records. -/
  have hmemP : ∀ a, a = h.a₀ ∨ a = h.a₁ ∨ a = h.a₂ → a ∈ h.ports := by
    intro a ha; rcases ha with rfl | rfl | rfl <;> simp [Trio.ports]
  have hmemR : ∀ x, x = h.r₀ ∨ x = h.r₁ ∨ x = h.r₂ ∨ x = h.r₃ ∨ x = h.r₄ ∨ x = h.r₅ →
      x ∈ h.records := by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Trio.records]
  have hpe : ∀ a ∈ h.ports, env.eval a = vctx.eval a :=
    fun a ha ↦ hA.eval (List.all_eq_true.mp hpfree a ha)
  have hre : ∀ x ∈ h.records, env.eval x.idx = vctx.eval x.idx :=
    fun x hx ↦ hA.eval (List.all_eq_true.mp hrec x hx)
  have hf : Fusion.Trio.Fits dc lw vctx h :=
    ⟨hfit _ (hmemP _ (Or.inl rfl)), hfit _ (hmemP _ (Or.inr (Or.inl rfl))),
      hfit _ (hmemP _ (Or.inr (Or.inr rfl)))⟩
  simp only [Bool.and_eq_true] at hdist hports
  obtain ⟨⟨hd01, hd23⟩, hd45⟩ := hdist
  obtain ⟨⟨hp01, hp02⟩, hp12⟩ := hports
  have happ : Fusion.Trio.Apart vctx h := by
    refine ⟨fun ⟨h1, h2⟩ ↦ sdistinct_sound env hd01 (Prod.ext h1.symm ?_),
      fun ⟨h1, h2⟩ ↦ sdistinct_sound env hd23 (Prod.ext h1.symm ?_),
      fun ⟨h1, h2⟩ ↦ sdistinct_sound env hd45 (Prod.ext h1.symm ?_)⟩
    · rw [hre _ (hmemR _ (Or.inl rfl)), hre _ (hmemR _ (Or.inr (Or.inl rfl)))]; exact h2.symm
    · rw [hre _ (hmemR _ (Or.inr (Or.inr (Or.inl rfl)))),
        hre _ (hmemR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact h2.symm
    · rw [hre _ (hmemR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        hre _ (hmemR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]; exact h2.symm
  set y₀ : Fin lw := ⟨dc + vctx.eval h.a₀, by have := hf.1; omega⟩ with hy₀
  set y₁ : Fin lw := ⟨dc + vctx.eval h.a₁, by have := hf.2.1; omega⟩ with hy₁
  set y₂ : Fin lw := ⟨dc + vctx.eval h.a₂, by have := hf.2.2; omega⟩ with hy₂
  have he₀ := hpe _ (hmemP _ (Or.inl rfl))
  have he₁ := hpe _ (hmemP _ (Or.inr (Or.inl rfl)))
  have he₂ := hpe _ (hmemP _ (Or.inr (Or.inr rfl)))
  have hy01 : y₀ ≠ y₁ := fun hh ↦ pdistinct_sound env hp01 (by
    rw [he₀, he₁]; have := congrArg Fin.val hh; simp only [hy₀, hy₁] at this; omega)
  have hy02 : y₀ ≠ y₂ := fun hh ↦ pdistinct_sound env hp02 (by
    rw [he₀, he₂]; have := congrArg Fin.val hh; simp only [hy₀, hy₂] at this; omega)
  have hy12 : y₁ ≠ y₂ := fun hh ↦ pdistinct_sound env hp12 (by
    rw [he₁, he₂]; have := congrArg Fin.val hh; simp only [hy₁, hy₂] at this; omega)
  have hys : ∀ y ∈ [y₀, y₁, y₂], ∃ a ∈ h.ports, y.val = dc + env.eval a := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨h.a₀, hmemP _ (Or.inl rfl), by simp only [hy₀]; rw [he₀]⟩
    · exact ⟨h.a₁, hmemP _ (Or.inr (Or.inl rfl)), by simp only [hy₁]; rw [he₁]⟩
    · exact ⟨h.a₂, hmemP _ (Or.inr (Or.inr rfl)), by simp only [hy₂]; rw [he₂]⟩
  /- §4. The target's statements and their representatives. -/
  obtain ⟨⟨⟨⟨-, hqP⟩, hq₁, hq₂, hqM⟩, hq₃, hqR⟩, ⟨hqF₁, hqF₄⟩, hqF₂, hqF₃⟩ := hqok
  obtain ⟨ch, hch⟩ := hqP
  obtain ⟨P₁, hP₁⟩ := qok_surgery hq₁
  obtain ⟨P₂, hP₂⟩ := qok_surgery hq₂
  obtain ⟨P₃, hP₃⟩ := qok_surgery hq₃
  obtain ⟨Pz, hPz⟩ := qok_readout hqR
  obtain ⟨Pm, hPm⟩ := hqM
  obtain ⟨Pm₁, hPm₁⟩ := hqF₁
  obtain ⟨Pm₄, hPm₄⟩ := hqF₄
  obtain ⟨Pq, hPq⟩ := hqF₂
  obtain ⟨Pq₃, hPq₃⟩ := hqF₃
  have e₁ : Pm = Pm₁ := by rw [hPm] at hPm₁; exact Option.some.inj hPm₁
  have e₄ : Pm = Pm₄ := by rw [hPm] at hPm₄; exact Option.some.inj hPm₄
  have e₃ : Pq = Pq₃ := by rw [hPq] at hPq₃; exact Option.some.inj hPq₃
  subst e₁ e₄ e₃
  set b := env.frame.logical + env.eval Γ.cur.logical with hbdef
  have hch' : M.deliver (.state .plus) ("LogicalAncilla", b, b + 1) = some ch := by
    have hh := hch
    simp only [Env.eval_add, Env.eval_lit, hA.lfam] at hh
    rw [← Nat.add_assoc] at hh
    exact hh
  obtain ⟨hb, hadd, hact⟩ := E.deliverPlus b ch hch'
  set xw : Fin lw := ⟨ancWire dc k b 0, hb⟩ with hxw
  have hxdc : dc ≤ xw.val := by simp only [hxw, ancWire]; omega
  have hqx : yq ≠ xw := hport_q xw hxdc
  have hgq := groundWord_vdata (dc := dc) (lw := lw) (k := k) hA hq hqp hqg hvq
  have hgqx := groundWord_vdata (dc := dc) (lw := lw) (k := k) (f := q.asX) hA hq hqp hqg hvx
  have hgz : groundWord dc lw k (env.ground (ancillaFactor Γ.cur.logical .z)) = some (.z, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .z hb
  have hgx : groundWord dc lw k (env.ground (ancillaFactor Γ.cur.logical .x)) = some (.x, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .x hb
  have hfam : ∀ (l : LTarget), (∀ f ∈ l, f.lfam = fam ∨ f.lfam = "LogicalAncilla") →
      ∀ f ∈ env.target l, f.1 = fam ∨ f.1 = "LogicalAncilla" := by
    intro l hl f hf'
    simp only [Env.target, List.mem_map] at hf'
    obtain ⟨f', hf'', rfl⟩ := hf'
    exact hl f' hf''
  have hqX : q.asX.lfam = fam := hq
  obtain ⟨hPV₁, hfix₁⟩ := E.logical _ [(.x, yq.val), (.z, xw.val)] P₁
    (hfam _ (by simp [ancillaFactor, hqX])) (by simp [groundWords, Env.target, hgqx, hgz, hyq]) hP₁
  obtain ⟨hPV₂, hfix₂⟩ := E.logical _ [(q.lkind, yq.val)] P₂
    (hfam _ (by simp [hq])) (by simp [groundWords, Env.target, hgq, hyq]) hP₂
  obtain ⟨hPV₃, hfix₃⟩ := E.logical _ [(.x, xw.val), (.x, yq.val)] P₃
    (hfam _ (by simp [ancillaFactor, hqX])) (by simp [groundWords, Env.target, hgqx, hgx, hyq]) hP₃
  obtain ⟨hPzV, -⟩ := E.logical _ [(.z, xw.val)] Pz
    (hfam _ (by simp [ancillaFactor])) (by simp [groundWords, Env.target, hgz]) hPz
  obtain ⟨hPmV, -⟩ := E.logical _ [(.x, yq.val)] Pm
    (hfam _ (by simp [hqX])) (by simp [groundWords, Env.target, hgqx, hyq]) hPm
  obtain ⟨hPqV, -⟩ := E.logical _ [(q.lkind, yq.val)] Pq
    (hfam _ (by simp [hq])) (by simp [groundWords, Env.target, hgq, hyq]) hPq
  have hZx : product lw [(.z, xw.val)] = wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix :=
    Fusion.product_port .z xw
  have hXx : product lw [(.x, xw.val)] = wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix :=
    Fusion.product_port .x xw
  rw [Fusion.product_pair, hXq_prod, hZx] at hPV₁
  rw [hZq_prod] at hPV₂
  rw [Fusion.product_pair, hXx, hXq_prod] at hPV₃
  rw [hZx] at hPzV
  rw [hXq_prod] at hPmV
  rw [hZq_prod] at hPqV
  /- §5. The target's kernel. -/
  set c₁ := Γ.cur.fused₁ with hc₁
  set c₂ := Γ.cur.had₂ π reserve₁ with hc₂
  set c₃ := Γ.cur.had₃ π reserve₁ reserve₂ with hc₃
  set c₄ := Γ.cur.had₄ π reserve₁ reserve₂ reserve₃ with hc₄
  have hwid : env.eval (c₄.readoutBand w).hi - env.eval (c₄.readoutBand w).lo = w := by
    simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  obtain ⟨hS₁, hmix₁⟩ := block_mix E qcall hM hchecks hR env
    [q.asX, ancillaFactor Γ.cur.logical .z] c₁ Γ.blk width₁ (hwidth₁ env) hP₁ hPV₁ hfix₁
  obtain ⟨hS₂, hmix₂⟩ := block_mix E qcall hM hchecks hR env [q] c₂ (Γ.blk + 1) width₂
    (hwidth₂ env) hP₂ hPV₂ hfix₂
  obtain ⟨hS₃, hmix₃⟩ := block_mix E qcall hM hchecks hR env
    [ancillaFactor Γ.cur.logical .x, q.asX] c₃ (Γ.blk + 2) width₃ (hwidth₃ env) hP₃ hPV₃ hfix₃
  have hRO := readout_implements qcall env (ancillaFactor Γ.cur.logical .z)
    (c₄.readoutBand w) hPz (by rw [hwid]; exact hw0)
  rw [hwid] at hRO
  have hpreI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.seq
        (.stmt (.alloc .logical ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩))
        (.stmt (.prepState .plus ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩))))
      (Kernel.deliver ch) := by
    intro u hu
    rw [runBody_seq, runBody_stmt, stmt_alloc, follow_pure, runBody_stmt,
      stmt_prepState M env .plus _ hch u hu]
    rfl
  have hpreC : Carries (Kernel.deliver ch) (fun cf ↦ cf.seam = .idle)
      (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp; simp only [Kernel.deliver, List.mem_singleton] at hp; subst hp; exact hcf
  have hROC : Carries (Kernel.readout Pz (env.recAt (c₄.readoutBand w).lo) w)
      (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp
    simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hcf
  set Kmid := Kernel.branch env (c₂.selector π) (Kernel.conjBy Pm) (Kernel.relabel id) with hKmid
  have hmidI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.stmt (.condFrame [.bits .cRec (c₂.selector π) 0] [q.asX]))) Kmid :=
    condFrame_implements M qcall env _ [q.asX] hPm
  have hmidC := branch_conj_carries env (c₂.selector π) Pm
  have hmidAdd : Kmid.Additive :=
    Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _)
  set Kf := ((Kernel.branch env (c₁.selector π) (Kernel.conjBy Pm) (Kernel.relabel id)).andThen
      (Kernel.branch env (c₄.readoutBand w) (Kernel.conjBy Pm) (Kernel.relabel id))).andThen
    ((Kernel.branch env (c₂.selector π) (Kernel.conjBy Pq) (Kernel.relabel id)).andThen
      (Kernel.branch env (c₃.selector π) (Kernel.conjBy Pq) (Kernel.relabel id))) with hKf
  have hKfC : Carries Kf (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (branch_conj_carries env _ Pm) (branch_conj_carries env _ Pm))
      (carries_andThen (branch_conj_carries env _ Pq) (branch_conj_carries env _ Pq))
  have hKfadd : Kf.Additive :=
    Kernel.andThen_additive (Kernel.andThen_additive
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _))
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _)))
      (Kernel.andThen_additive
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _))
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _)))
  have hKfI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.seq (.seq
          (.stmt (.condFrame [.bits .cRec (c₁.selector π) 0] [q.asX]))
          (.stmt (.condFrame [.bits .cRec (c₄.readoutBand w) 0] [q.asX])))
        (.seq (.stmt (.condFrame [.bits .cRec (c₂.selector π) 0] [q]))
          (.stmt (.condFrame [.bits .cRec (c₃.selector π) 0] [q]))))) Kf :=
    implementsOn_seq M env qcall
      (implementsOn_seq M env qcall (condFrame_implements M qcall env _ [q.asX] hPm)
        (condFrame_implements M qcall env _ [q.asX] hPm) (branch_conj_carries env _ Pm))
      (implementsOn_seq M env qcall (condFrame_implements M qcall env _ [q] hPq)
        (condFrame_implements M qcall env _ [q] hPq) (branch_conj_carries env _ Pq))
      (carries_andThen (branch_conj_carries env _ Pm) (branch_conj_carries env _ Pm))
  set B₁ := blockKernel M env [q.asX, ancillaFactor Γ.cur.logical .z]
    (c₁.merged π [q.asX, ancillaFactor Γ.cur.logical .z] Γ.blk) P₁ π.rounds (c₁.syndrome width₁)
    with hB₁
  set B₂ := blockKernel M env [q] (c₂.merged π [q] (Γ.blk + 1)) P₂ π.rounds (c₂.syndrome width₂)
    with hB₂
  set B₃ := blockKernel M env [ancillaFactor Γ.cur.logical .x, q.asX]
    (c₃.merged π [ancillaFactor Γ.cur.logical .x, q.asX] (Γ.blk + 2)) P₃ π.rounds
    (c₃.syndrome width₃) with hB₃
  set RO := Kernel.readout Pz (env.recAt (c₄.readoutBand w).lo) w with hRO'
  set K := (((Kernel.deliver ch).andThen (B₁.andThen (B₂.andThen Kmid))).andThen
    (B₃.andThen RO)).andThen Kf with hK
  have hC₁₂ : Carries (B₁.andThen (B₂.andThen Kmid)) (fun cf ↦ cf.seam = .idle)
      (fun cf ↦ cf.seam = .idle) :=
    carries_andThen hS₁.2 (carries_andThen hS₂.2 hmidC)
  have hKC : Carries K (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (carries_andThen hpreC hC₁₂) (carries_andThen hS₃.2 hROC))
      hKfC
  have hKadd : K.Additive := Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.andThen_additive (Kernel.deliver_additive hadd) (Kernel.andThen_additive
      (blockKernel_additive M env _ _ _ _ _) (Kernel.andThen_additive
        (blockKernel_additive M env _ _ _ _ _) hmidAdd)))
    (Kernel.andThen_additive (blockKernel_additive M env _ _ _ _ _)
      (Kernel.readout_additive _ _ _))) hKfadd
  have hKI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env
        (hadBlock π q Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ width₃ reserve₃ w)) K :=
    implementsOn_seq M env qcall
      (implementsOn_seq M env qcall
        (implementsOn_seq M env qcall hpreI
          (implementsOn_seq M env qcall hS₁.1
            (implementsOn_seq M env qcall hS₂.1 hmidI hS₂.2) hS₁.2) hpreC)
        (implementsOn_seq M env qcall hS₃.1 hRO hS₃.2) (carries_andThen hpreC hC₁₂))
      hKfI (carries_andThen (carries_andThen hpreC hC₁₂) (carries_andThen hS₃.2 hROC))
  refine ⟨K, ⟨hKadd, hKI, hKC⟩, fun s tt hr ↦ ?_⟩
  obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
  obtain ⟨tq, tr, ty, tse, tsrc⟩ := tt
  have hq' : tq = encodeDensity E.V Rx ⊗ₖ zeroState := hqt
  have hse : tse = .idle := hr.seam
  subst hq' hse
  /- §6. The source run: sixty-four branches, each `1/128 · √2H (view R) √2H†` on the view. -/
  set ω' := ω.killSrcs [y₀, y₁, y₂] with hω'
  have hax : product lw [if xFirst then ((FormalRV.PPM.Prog.PKind.x),
      vctx.eval q.patch * k + vctx.eval q.logical) else (q.lkind,
        vctx.eval q.patch * k + vctx.eval q.logical)] = wireOp lw yq (Fusion.hAxisM xFirst) := by
    cases xFirst
    · simpa [Fusion.hAxisM] using hZq_prod
    · simpa [Fusion.hAxisM] using hXq_prod
  have hax' : product lw [if xFirst then (q.lkind, vctx.eval q.patch * k + vctx.eval q.logical)
      else ((FormalRV.PPM.Prog.PKind.x), vctx.eval q.patch * k + vctx.eval q.logical)] =
      wireOp lw yq (Fusion.hAxisM' xFirst) := by
    cases xFirst
    · simpa [Fusion.hAxisM'] using hXq_prod
    · simpa [Fusion.hAxisM'] using hZq_prod
  have hrun := Fusion.runBase_had vctx q xFirst h hvq hvx hf happ s
  rw [hax, hax'] at hrun
  obtain ⟨S, hS, hSlen, hSq, hSr⟩ : ∃ S : List (SState lw),
      vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.hadamard q xFirst h)) s = .ok S ∧
        S.length = 64 ∧
      (∀ s' ∈ S, ω'.clean s'.quantum =
        (1 / 128 : ℂ) • (wireOp lw yq Fusion.hMat * ω'.view Rx * (wireOp lw yq Fusion.hMat)ᴴ)) ∧
      (∀ s' ∈ S, ∀ reg i, (∀ x ∈ h.records, ¬ (reg = x.reg ∧ i = env.eval x.idx)) →
        s'.records reg i = s.records reg i) := by
    refine ⟨_, hrun, Fusion.trioBranches_length .., fun s' hs' ↦ ?_, fun s' hs' reg i hi ↦ ?_⟩
    · exact Fusion.hadBranches_view xFirst hy01 hy02 hy12
        (fun v hv ↦ hport_q v (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;> exact Nat.le_add_right _ _))
        (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) _ (hPo.data yq.val yq.isLt hqd) hsq s' hs'
    · exact Fusion.trioBranches_records _ _ _ _ _ _ _ h _ s reg i
        (fun x hx hh ↦ hi x hx ⟨hh.1, by rw [hre x hx]; exact hh.2⟩) s' hs'
  /- §7. The target run, as a mixture of sixteen branches. -/
  have hdel : (Kernel.deliver ch).apply
      (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width) =
      [⟨encodeDensity E.V (prepW lw (fun _ : Fin 1 ↦ xw) WireView.plusKet Rx) ⊗ₖ zeroState, tr,
        ty, .idle, tsrc⟩] := by
    simp only [Kernel.apply, Kernel.deliver, List.map_cons, List.map_nil, discardAncilla_tensor,
      zeroState_trace, one_smul, hact]
    rfl
  set R₀ := prepW lw (fun _ : Fin 1 ↦ xw) WireView.plusKet Rx with hR₀
  set P1F : Density lw := Xq * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix with hP1F
  set P3F : Density lw := wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix * Xq with hP3F
  set rec1 : Bool → Nat → Bool := fun a ↦ mergedRecords tr (env.recAt c₁.records) a π.rounds
    with hrec1
  set rec2 : Bool → Bool → Nat → Bool := fun a β ↦
    mergedRecords (rec1 a) (env.recAt c₂.records) β π.rounds with hrec2
  set Q2 : Bool → Bool → Density lw := fun a β ↦
    projHalf Zq β * (projHalf P1F a * R₀ * projHalf P1F a) * projHalf Zq β with hQ2
  obtain ⟨y₁', hm₁⟩ := hmix₁ R₀ tr ty tsrc
  have h2 := fun a : Bool ↦ hmix₂ (projHalf P1F a * R₀ * projHalf P1F a) (rec1 a) y₁' tsrc
  choose y₂' hm₂ using h2
  set G2 : Bool → List (TState width) := fun a ↦ [false, true].map fun β ↦
    (⟨encodeDensity E.V (Q2 a β) ⊗ₖ zeroState, rec2 a β, y₂' a, .idle, tsrc⟩ : TState width)
    with hG2
  have hchain2 := mix_bind_idx (blockKernel_additive M env _ _ _ _ _) [false, true] _ hm₁ G2
    (fun a _ ↦ hm₂ a)
  -- the middle frame
  have hO₂ : env.recAt c₂.records = env.recAt Γ.cur.records + 2 * π.rounds := by
    simp only [hc₂, Env.recAt, Cursors.had₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
      Env.eval_lit]
    omega
  have hO₃ : env.recAt c₃.records = env.recAt Γ.cur.records + 4 * π.rounds := by
    simp only [hc₃, Env.recAt, Cursors.had₃, Cursors.had₂, Cursors.fused₁, Cursors.advance,
      Env.eval_add, Env.eval_lit]
    omega
  have hO₄ : env.recAt (c₄.readoutBand w).lo = env.recAt Γ.cur.records + 6 * π.rounds := by
    simp only [hc₄, Env.recAt, Cursors.readoutBand, Cursors.had₄, Cursors.had₃, Cursors.had₂,
      Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hO₄h : env.recAt (c₄.readoutBand w).hi = env.recAt (c₄.readoutBand w).lo + w := by
    simp only [Env.recAt, Cursors.readoutBand, Env.eval_add, Env.eval_lit]
    omega
  have hsel : ∀ c : Cursors, env.recAt (c.selector π).lo = env.recAt c.records + 2 * π.rounds - 2 ∧
      env.recAt (c.selector π).hi = env.recAt c.records + 2 * π.rounds := by
    intro c
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
        Env.eval_lit] <;> omega
  have hc₁r : env.recAt c₁.records = env.recAt Γ.cur.records := by
    simp only [hc₁, Env.recAt, Cursors.fused₁]
  have hpar2 : ∀ a β : Bool,
      parity (rec2 a β) (env.recAt (c₂.selector π).lo) (env.recAt (c₂.selector π).hi) = β := by
    intro a β
    rw [(hsel c₂).1, (hsel c₂).2]
    exact final_pair_parity _ _ β π.rounds hR
  set st2m : Bool → Bool → TState width := fun a β ↦
    ⟨encodeDensity E.V (Fusion.frameIf Xq β (Q2 a β)) ⊗ₖ zeroState, rec2 a β, y₂' a, .idle, tsrc⟩
    with hst2m
  have hmidApply : ∀ a β, Kmid.apply
      (⟨encodeDensity E.V (Q2 a β) ⊗ₖ zeroState, rec2 a β, y₂' a, .idle, tsrc⟩ : TState width) =
      [st2m a β] := by
    intro a β
    rw [hKmid, branch_conj_apply]
    simp only [Config.with_config, Config.with_quantum, State.config_records]
    show [_] = [_]
    rw [show (rec2 a β) = (rec2 a β) from rfl, hpar2 a β]
    rw [show encodeDensity E.V (Q2 a β) ⊗ₖ zeroState = encoded E (Q2 a β) from rfl,
      frame_encoded E hPmV β]
    rfl
  set idx : List (Bool × Bool) := [false, true].flatMap fun a ↦ [false, true].map fun β ↦ (a, β)
    with hidx
  have hchainM : mix ((((B₁.apply ⟨encodeDensity E.V R₀ ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩).flatMap
      B₂.apply).flatMap Kmid.apply)) = mix (idx.map fun p ↦ st2m p.1 p.2) := by
    rw [mix_flatMap_congr hmidAdd hchain2]
    congr 1
    simp only [hG2, hidx, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.cons_append, List.nil_append, hmidApply]
  have h3 := fun p : Bool × Bool ↦ hmix₃ (Fusion.frameIf Xq p.2 (Q2 p.1 p.2)) (rec2 p.1 p.2)
    (y₂' p.1) tsrc
  choose y₃' hm₃ using h3
  set rec3 : Bool × Bool → Bool → Nat → Bool := fun p γ ↦
    mergedRecords (rec2 p.1 p.2) (env.recAt c₃.records) γ π.rounds with hrec3
  set Q3 : Bool × Bool → Bool → Density lw := fun p γ ↦
    projHalf P3F γ * Fusion.frameIf Xq p.2 (Q2 p.1 p.2) * projHalf P3F γ with hQ3
  set G3 : Bool × Bool → List (TState width) := fun p ↦ [false, true].map fun γ ↦
    (⟨encodeDensity E.V (Q3 p γ) ⊗ₖ zeroState, rec3 p γ, y₃' p, .idle, tsrc⟩ : TState width)
    with hG3
  have hchain3 := mix_bind_idx (blockKernel_additive M env _ _ _ _ _) idx
    (fun p ↦ st2m p.1 p.2) hchainM G3 (fun p _ ↦ hm₃ p)
  have hKapply : K.apply (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width) =
      (((((B₁.apply ⟨encodeDensity E.V R₀ ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩).flatMap
        B₂.apply).flatMap Kmid.apply).flatMap B₃.apply).flatMap RO.apply).flatMap Kf.apply := by
    have f23 : (B₂.andThen Kmid).apply = fun u ↦ (B₂.apply u).flatMap Kmid.apply :=
      funext fun u ↦ Kernel.apply_andThen _ _ u
    have f3R : (B₃.andThen RO).apply = fun u ↦ (B₃.apply u).flatMap RO.apply :=
      funext fun u ↦ Kernel.apply_andThen _ _ u
    rw [hK, Kernel.apply_andThen, Kernel.apply_andThen, Kernel.apply_andThen, hdel,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Kernel.apply_andThen, f23, f3R,
      ← List.flatMap_assoc, ← List.flatMap_assoc]
  have hmixK := mix_flatMap_congr hKfadd (mix_flatMap_congr (Kernel.readout_additive Pz
    (env.recAt (c₄.readoutBand w).lo) w) hchain3)
  rw [← hKapply] at hmixK
  set T16 := ((idx.flatMap G3).flatMap RO.apply).flatMap Kf.apply with hT16
  /- §8. The wiring after the gate: the three ports are dead. -/
  have hsrc_data : ∀ (v : Nat) (hv : v < lw), v < dc → ω'.src ⟨v, hv⟩ = some ⟨v, hv⟩ := by
    intro v hv hvd
    rw [hω', Wiring.killSrcs_src, hPo.data v hv hvd]
    simp only
    rw [if_neg]
    intro hm
    obtain ⟨a, -, hya⟩ := hys _ hm
    simp only at hya
    omega
  have hPo' : PortsOK dc k env (Γ.afterHad π reserve₁ reserve₂ reserve₃ w h.ports h.records) ω' := by
    refine ⟨hPo.lfam, hsrc_data, ?_, ?_⟩
    · show PHolds env dc k ω' (fun _ ↦ False) (h.ports.map PEntry.mask ++ Γ.ports)
      refine pholds_prepend env dc k ω' Γ.ports _ _ (fun e he _ ↦ ?_) ?_
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
        trivial
      · refine pholds_weaken env dc k ω' Γ.ports _ _ (fun i hi ↦ ?_)
          (pholds_frame env dc k ω ω' (fun i ↦ ∃ a ∈ h.ports, i = env.eval a)
            (fun e v he hS ↦ ?_) Γ.ports _ hPo.holds)
        · rcases hi with hF | ⟨a, ha, hh⟩
          · exact hF.elim
          · exact Or.inr ⟨.mask a, List.mem_map.mpr ⟨a, ha, rfl⟩, hh⟩
        · rw [hω', Wiring.killSrcs_src, he]
          simp only
          rw [if_neg]
          intro hm
          apply hS
          obtain ⟨a, ha, hya⟩ := hys _ hm
          exact ⟨a, ha, by omega⟩
    · show LiveBelow dc k ω'
        (env.frame.logical + env.eval (Γ.cur.had₅ π reserve₁ reserve₂ reserve₃ w).logical)
      have hlog : env.eval (Γ.cur.had₅ π reserve₁ reserve₂ reserve₃ w).logical =
          env.eval Γ.cur.logical + 1 := by
        simp only [Cursors.had₅, Cursors.had₄, Cursors.had₃, Cursors.had₂, Cursors.fused₁,
          Cursors.advance, Env.eval_add, Env.eval_lit]
      rw [hlog]
      refine LiveBelow.mono (c := b) (fun e he hs ↦ ?_) (by omega)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      exact hPo.below e he (by simp [(ω.killSrcs_src_some hv).2])
  /- §9. Each of the sixteen target branches. -/
  have hxdead : ω'.src xw = none := by
    have h0 : ω.src xw = none := by
      cases hh : ω.src xw with
      | none => rfl
      | some v =>
          exfalso
          have := hPo.below xw hxdc (by simp [hh])
          exact lt_irrefl _ this
    rw [hω', Wiring.killSrcs_src, h0]
  have hliftH : ω'.Lifts (wireOp lw yq Fusion.hMat) (wireOp lw yq Fusion.hMat) :=
    ω'.lifts_wireOp (hsrc_data yq.val yq.isLt hqd) _
  have hK3_apply : ∀ (ρ : Density lw) (v : TState width),
      v.quantum = encodeDensity E.V ρ ⊗ₖ zeroState →
      RO.apply v =
        [false, true].map fun e ↦ ({ v.config with records := (readoutRecords v.records
          (env.recAt (c₄.readoutBand w).lo) w e) } : Config).with
          (encoded E (projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e * ρ *
            projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e)) := by
    intro ρ v hv
    rw [hRO', readout_apply, hv]
    simp only [readout_encoded E (hM.logical_hermitian _ Pz hPz) hPzV]
  have hKf_apply : ∀ (v : TState width) (ρ : Density lw), v.quantum = encoded E ρ →
      Kf.apply v = [v.config.with (encoded E (Fusion.frameIf Zq
        (parity v.records (env.recAt (c₃.selector π).lo) (env.recAt (c₃.selector π).hi))
        (Fusion.frameIf Zq
          (parity v.records (env.recAt (c₂.selector π).lo) (env.recAt (c₂.selector π).hi))
          (Fusion.frameIf Xq
            (parity v.records (env.recAt (c₄.readoutBand w).lo) (env.recAt (c₄.readoutBand w).hi))
            (Fusion.frameIf Xq
              (parity v.records (env.recAt (c₁.selector π).lo) (env.recAt (c₁.selector π).hi))
              ρ)))))] := by
    intro v ρ hv
    rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, branch_conj_apply, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Kernel.apply_andThen, branch_conj_apply, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, branch_conj_apply]
    simp only [Config.with_config, Config.with_quantum, Config.with_records, State.config_records]
    rw [hv, frame_encoded E hPmV, frame_encoded E hPmV, frame_encoded E hPqV,
      frame_encoded E hPqV]
  set r4f : Bool × Bool → Bool → Bool → Nat → Bool := fun p γ e ↦
    readoutRecords (rec3 p γ) (env.recAt (c₄.readoutBand w).lo) w e with hr4f
  have hpar : ∀ (p : Bool × Bool) (γ e : Bool),
      parity (r4f p γ e) (env.recAt (c₁.selector π).lo) (env.recAt (c₁.selector π).hi) = p.1 ∧
      parity (r4f p γ e) (env.recAt (c₂.selector π).lo) (env.recAt (c₂.selector π).hi) = p.2 ∧
      parity (r4f p γ e) (env.recAt (c₃.selector π).lo) (env.recAt (c₃.selector π).hi) = γ ∧
      parity (r4f p γ e) (env.recAt (c₄.readoutBand w).lo) (env.recAt (c₄.readoutBand w).hi) =
        e := by
    intro p γ e
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hsel c₁).1, (hsel c₁).2]
      refine (parity_congr (rec1 p.1) (r4f p γ e) _ _ (fun j _ hj ↦ ?_)).trans
        (final_pair_parity tr _ p.1 π.rounds hR)
      show readoutRecords (mergedRecords (mergedRecords (rec1 p.1) _ p.2 π.rounds) _ γ π.rounds)
        _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₄]; rw [hc₁r] at hj; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₃]; rw [hc₁r] at hj; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; rw [hc₁r] at hj; omega)]
    · rw [(hsel c₂).1, (hsel c₂).2]
      refine (parity_congr (rec2 p.1 p.2) (r4f p γ e) _ _ (fun j _ hj ↦ ?_)).trans
        (final_pair_parity _ _ p.2 π.rounds hR)
      show readoutRecords (mergedRecords (rec2 p.1 p.2) _ γ π.rounds) _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₄]; rw [hO₂] at hj; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₃]; rw [hO₂] at hj; omega)]
    · rw [(hsel c₃).1, (hsel c₃).2]
      refine (parity_congr (rec3 p γ) (r4f p γ e) _ _ (fun j _ hj ↦ ?_)).trans
        (final_pair_parity _ _ γ π.rounds hR)
      show readoutRecords _ _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₄]; rw [hO₃] at hj; omega)]
    · rw [hO₄h]
      exact readoutRecords_parity _ _ w e hw0
  have hT16u : ∀ u ∈ T16, u.seam = .idle ∧ u.source = tsrc ∧
      (∀ j, j < env.recAt Γ.cur.records → u.records j = tr j) ∧
      ∃ Rf : Density lw, u.quantum = encoded E Rf ∧
        ω'.view ((1 / 4 : ℂ) • Rf) =
          (1 / 128 : ℂ) • (wireOp lw yq Fusion.hMat * ω'.view Rx * (wireOp lw yq Fusion.hMat)ᴴ) := by
    intro u hu
    rw [hT16] at hu
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨v₃, hv₃, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨p, -, hv₃⟩ := List.mem_flatMap.mp hv₃
    simp only [hG3] at hv₃
    obtain ⟨γ, -, hv₃⟩ := List.mem_map.mp hv₃
    rw [hK3_apply _ v₃ (by rw [← hv₃])] at hv
    obtain ⟨e, -, hv⟩ := List.mem_map.mp hv
    rw [hKf_apply v _ (by rw [← hv]; rfl)] at hu
    rw [List.mem_singleton] at hu
    have hvrec : v.records = r4f p γ e := by rw [← hv, ← hv₃]; rfl
    have hvseam : v.seam = .idle := by rw [← hv, ← hv₃]; rfl
    have hvsrc : v.source = tsrc := by rw [← hv, ← hv₃]; rfl
    subst hu
    obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := hpar p γ e
    refine ⟨hvseam, hvsrc, fun j hj ↦ ?_, _, rfl, ?_⟩
    · show v.records j = tr j
      rw [hvrec]
      simp only [hr4f, hrec3, hrec2, hrec1]
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₄]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega),
        mergedRecords_below tr (env.recAt c₁.records) p.1 π.rounds j (by rw [hc₁r]; exact hj)]
    · rw [hvrec, hp₁, hp₂, hp₃, hp₄]
      simp only [hQ3, hQ2, hP1F, hP3F, hR₀]
      rw [Fusion.had_gate_density hqx (fun _ ↦ xw) rfl p.1 p.2 γ e Rx, smul_smul,
        Wiring.view_smul, ω'.lifts_conj hliftH (ω'.lifts_conjTranspose hliftH),
        Fusion.ecol, ω'.view_dead_col hxdead]
      have hcoef : ((if e then (0 : ℂ) else 1) * star (if e then (0 : ℂ) else 1) +
          (if e then (1 : ℂ) else 0) * star (if e then (1 : ℂ) else 0)) = 1 := by
        cases e <;> simp
      rw [hcoef, one_smul]
      norm_num
  have hT16len : T16.length = 16 := by
    have hKf1 : ∀ v : TState width, (Kf.apply v).length = 1 := by
      intro v
      rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply]
      simp [branch_conj_apply, Kernel.apply_andThen]
    simp [hT16, hKf1, hRO', readout_apply, hG3, hidx]
  /- §10. Pairing: four equal parts of each target branch, one per source branch. -/
  set T' := T16.flatMap fun u ↦ List.replicate 4 (u.config.with ((1 / 4 : ℂ) • u.quantum))
    with hT'
  have hT'len : T'.length = 64 := by
    rw [hT', List.length_flatMap]
    simp only [List.length_replicate, List.map_const', List.sum_replicate, hT16len, smul_eq_mul]
  /- §11. The relation, branch by branch. -/
  have hsplit := mix_split 4 (by norm_num) T16
  simp only [Nat.cast_ofNat] at hsplit
  refine ⟨S, hS, fun u hu ↦ ?_, T', hmixK.trans hsplit.symm,
    forall₂_of_all (by rw [hSlen, hT'len]) fun s' hs' u' hu' ↦ ?_⟩
  · simp only [Kernel.apply, List.mem_map] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    exact hKC _ rfl p hp
  obtain ⟨u, hu, hu'⟩ := List.mem_flatMap.mp hu'
  have hu'eq := List.eq_of_mem_replicate hu'
  subst hu'eq
  obtain ⟨hseam, hsrcu, hrecs, Rf, hRfq, hview⟩ := hT16u u hu
  refine ⟨⟨ω', (1 / 4 : ℂ) • Rf, hPo', ?_, ?_⟩, hseam, ?_, ?_, ?_⟩
  · show (1 / 4 : ℂ) • u.quantum = encoded E ((1 / 4 : ℂ) • Rf)
    rw [hRfq, encoded_smul]
  · rw [hSq s' hs', hview]
  · show Holds env s'.records u.records (fun _ _ ↦ False)
      (h.records.map Entry.barrier ++ Γ.recs)
    refine holds_barriers env _ _ Γ.recs h.records _
      (fun reg i ↦ ∃ x ∈ h.records, reg = x.reg ∧ i = env.eval x.idx)
      (fun reg i hri ↦ Or.inr (by obtain ⟨x, hx, rfl, rfl⟩ := hri; exact ⟨x, hx, rfl, env, rfl⟩))
      ?_
    exact holds_frame env (env.recAt Γ.cur.records) s.records s'.records tr u.records hrecs
      Γ.recs _ (fun reg i hn ↦ hSr s' hs' reg i (fun x hx hh ↦ hn ⟨x, hx, hh.1, hh.2⟩)) hr.fresh
      (holds_weaken _ _ _ _ _ _ (fun _ _ hh ↦ hh.elim) hr.holds)
  · show Fresh env (env.recAt (Γ.cur.had₅ π reserve₁ reserve₂ reserve₃ w).records)
      (h.records.map Entry.barrier ++ Γ.recs)
    exact fresh_barriers env _ Γ.recs _ (fresh_mono env (by
      simp only [Env.recAt, Cursors.had₅, Cursors.had₄, Cursors.had₃, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]; omega) Γ.recs hr.fresh)
  · intro r hrm
    show u.source r = s'.records r
    rw [hsrcu]
    refine (hr.mirror r hrm).trans ?_
    funext i
    exact (hSr s' hs' r i (fun x hx hh ↦ hmir' x hx (by rw [← hh.1]; exact hrm))).symm


set_option maxHeartbeats 4000000 in
/-- **A-FusedPair is sound**: the lattice-surgery CNOT from `c` onto `X_t X_u` simulates ppmc's
`CX(c,t) CX(c,u)` with its two `Z_c` quarters merged: its five steps run into `4⁴` branches
(`FuseSteps`), each `1/256 · G (view R) G†` with `G = Π₊(Z_c) + Π₋(Z_c) X_t X_u` (`pair_op`). -/
theorem simK_fusedPair (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = nchecks)
    (hR : 0 < π.rounds) {vctx : VContext} {env : Env} (hA : Agrees fam vctx env)
    (Γ : LState) {c t u : LFactor} {p : Trio} {a₃ : IdxExpr} {r₆ r₇ : CSite} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam = fam) (ht : t.lfam = fam) (hu : u.lfam = fam)
    (hfree : opsFree [.data c, .data t, .data u] = true)
    (hpfree : (p.ports ++ [a₃]).all srcFree = true)
    (hrec : (p.records ++ [r₆, r₇]).all (fun r ↦ srcFree r.idx) = true)
    (hdist : (sdistinct p.r₀ p.r₁ && sdistinct p.r₂ p.r₃ && sdistinct p.r₄ p.r₅ &&
      sdistinct r₆ r₇) = true)
    (hkind : c.lkind = .z ∧ t.lkind = .x ∧ u.lkind = .x)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π.rounds *
      ((parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])).length * nchecks))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π.rounds *
      ((parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t, u])).length * nchecks))
    (hw0 : 0 < w)
    (hmir : (p.records ++ [r₆, r₇]).all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK dc lw k callOK vctx (.leaf (.fusedPair c t u p a₃ r₆ r₇)))
    (hq : QOK M qcallOK env
      (fusedBlock π c [t, u] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFused π reserve₁ reserve₂ w (p.ports ++ [a₃]) (p.records ++ [r₆, r₇]))
      (vevalBody (vLeaf dc lw k) vcall vctx (.leaf (.fusedPair c t u p a₃ r₆ r₇)))
      (runBody M qcall env
        (fusedBlock π c [t, u] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
  obtain ⟨⟨wc, wt, wu, hwords, hct, hcu, htu⟩, hfit⟩ := hok
  obtain ⟨hvc, hvt, hvu⟩ := vWords_triple hwords
  obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvc
  obtain ⟨hwt, htl, htd⟩ := vWord_data hvt
  obtain ⟨hwu, hul, hud⟩ := vWord_data hvu
  subst hwc hwt hwu
  obtain ⟨hkc, hkt, hku⟩ := hkind
  have hmir' : ∀ x ∈ p.records ++ [r₆, r₇], x.reg ∉ Γ.mirror := by
    intro x hx hm
    have := List.all_eq_true.mp hmir x hx
    simp [hm] at this
  set yc : Fin lw := ⟨vctx.eval c.patch * k + vctx.eval c.logical, hcl⟩ with hyc
  set yt : Fin lw := ⟨vctx.eval t.patch * k + vctx.eval t.logical, htl⟩ with hyt
  set yu : Fin lw := ⟨vctx.eval u.patch * k + vctx.eval u.logical, hul⟩ with hyu
  have hct' : yc ≠ yt := fun h ↦ hct (congrArg Fin.val h)
  have hcu' : yc ≠ yu := fun h ↦ hcu (congrArg Fin.val h)
  have htu' : yt ≠ yu := fun h ↦ htu (congrArg Fin.val h)
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  set Xt : Density lw := wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix with hXtdef
  set Xu : Density lw := wireOp lw yu (FormalRV.BQCode.Pauli.X).toMatrix with hXudef
  have hA_prod : product lw [(c.lkind, vctx.eval c.patch * k + vctx.eval c.logical)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  have hXt_prod : product lw [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical)] = Xt := by
    rw [hkt]; exact Fusion.product_port .x yt
  have hXu_prod : product lw [(u.lkind, vctx.eval u.patch * k + vctx.eval u.logical)] = Xu := by
    rw [hku]; exact Fusion.product_port .x yu
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hXtsq : Xt * Xt = 1 := Fusion.wireOp_pauliX_sq yt
  have hXusq : Xu * Xu = 1 := Fusion.wireOp_pauliX_sq yu
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  have hXth : Xtᴴ = Xt := Fusion.wireOp_pauliX_herm yt
  have hXuh : Xuᴴ = Xu := Fusion.wireOp_pauliX_herm yu
  have hAXt : Xt * A = A * Xt := WireView.wireOp_comm (Ne.symm hct') _ _
  have hAXu : Xu * A = A * Xu := WireView.wireOp_comm (Ne.symm hcu') _ _
  have hXtXu : Xu * Xt = Xt * Xu := WireView.wireOp_comm (Ne.symm htu') _ _
  have hinv : ∀ {P Q : Density lw}, P * P = 1 → Q * Q = 1 → Q * P = P * Q →
      P * Q * (P * Q) = 1 := fun {P Q} hP hQ hPQ ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Q, hPQ, Matrix.mul_assoc, hQ, Matrix.mul_one,
      hP]
  have hherm : ∀ {P Q : Density lw}, Pᴴ = P → Qᴴ = Q → Q * P = P * Q → (P * Q)ᴴ = P * Q :=
    fun {P Q} hP hQ hPQ ↦ by rw [Matrix.conjTranspose_mul, hP, hQ, hPQ]
  set tws : List Word := [(t.lkind, vctx.eval t.patch * k + vctx.eval t.logical),
    (u.lkind, vctx.eval u.patch * k + vctx.eval u.logical)] with htwsdef
  have hB : product lw tws = Xt * Xu := by rw [htwsdef, Fusion.product_pair, hXt_prod, hXu_prod]
  have hts : ∀ f ∈ [t, u], f.lfam = fam := fun f hf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ht
    · exact hu
  have htws : Fusion.DataWords dc lw tws := fun v hv ↦ by
    simp only [htwsdef, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨htd, htl⟩
    · exact ⟨hud, hul⟩
  have hyct' : ∀ v ∈ tws, v.2 ≠ yc.val := fun v hv ↦ by
    simp only [htwsdef, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact fun h ↦ hct h.symm
    · exact fun h ↦ hcu h.symm
  /- The source's five steps. -/
  have hpe : ∀ a ∈ p.ports ++ [a₃], env.eval a = vctx.eval a :=
    fun a ha ↦ hA.eval (List.all_eq_true.mp hpfree a ha)
  have hre : ∀ x ∈ p.records ++ [r₆, r₇], env.eval x.idx = vctx.eval x.idx :=
    fun x hx ↦ hA.eval (List.all_eq_true.mp hrec x hx)
  simp only [Bool.and_eq_true] at hdist
  obtain ⟨⟨⟨hd01, hd23⟩, hd45⟩, hd67⟩ := hdist
  have hapart : ∀ (x y : CSite), x ∈ p.records ++ [r₆, r₇] → y ∈ p.records ++ [r₆, r₇] →
      sdistinct x y = true → ¬ (y.reg = x.reg ∧ vctx.eval y.idx = vctx.eval x.idx) :=
    fun x y hx hy hd ⟨h1, h2⟩ ↦ sdistinct_sound env hd (Prod.ext h1.symm (by
      rw [hre x hx, hre y hy]; exact h2.symm))
  have hmR : ∀ x, x = p.r₀ ∨ x = p.r₁ ∨ x = p.r₂ ∨ x = p.r₃ ∨ x = p.r₄ ∨ x = p.r₅ ∨ x = r₆ ∨
      x = r₇ → x ∈ p.records ++ [r₆, r₇] := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Trio.records]
  have hmP : ∀ a, a = p.a₀ ∨ a = p.a₁ ∨ a = p.a₂ ∨ a = a₃ → a ∈ p.ports ++ [a₃] := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [Trio.ports]
  have hsteps : ∀ st ∈ Fusion.pairSteps c t u p a₃ r₆ r₇, st.OK dc lw k vctx := by
    intro st hst
    simp only [Fusion.pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, Fusion.vWords_two hvc hvt, fun v hv ↦ ?_, ?_, ?_, hfit _ (hmP _ (Or.inl rfl)),
        hapart _ _ (hmR _ (Or.inl rfl)) (hmR _ (Or.inr (Or.inl rfl))) hd01⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨hcd, hcl⟩
        · exact ⟨htd, htl⟩
      · rw [Fusion.product_pair, hA_prod, hXt_prod]; exact hinv hAsq hXtsq hAXt
      · rw [Fusion.product_pair, hA_prod, hXt_prod]; exact hherm hAh hXth hAXt
    · refine ⟨_, Fusion.vWords_one hvc, fun v hv ↦ ?_⟩
      rw [List.mem_singleton.mp hv]; exact ⟨hcd, hcl⟩
    · refine ⟨_, Fusion.vWords_one hvt, fun v hv ↦ ?_, ?_, ?_,
        hfit _ (hmP _ (Or.inr (Or.inl rfl))),
        hapart _ _ (hmR _ (Or.inr (Or.inr (Or.inl rfl))))
          (hmR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hd23⟩
      · rw [List.mem_singleton.mp hv]; exact ⟨htd, htl⟩
      · rw [hXt_prod]; exact hXtsq
      · rw [hXt_prod]; exact hXth
    · refine ⟨_, Fusion.vWords_two hvc hvu, fun v hv ↦ ?_, ?_, ?_,
        hfit _ (hmP _ (Or.inr (Or.inr (Or.inl rfl)))),
        hapart _ _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hd45⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨hcd, hcl⟩
        · exact ⟨hud, hul⟩
      · rw [Fusion.product_pair, hA_prod, hXu_prod]; exact hinv hAsq hXusq hAXu
      · rw [Fusion.product_pair, hA_prod, hXu_prod]; exact hherm hAh hXuh hAXu
    · refine ⟨_, Fusion.vWords_one hvu, fun v hv ↦ ?_, ?_, ?_,
        hfit _ (hmP _ (Or.inr (Or.inr (Or.inr rfl)))),
        hapart _ _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) hd67⟩
      · rw [List.mem_singleton.mp hv]; exact ⟨hud, hul⟩
      · rw [hXu_prod]; exact hXusq
      · rw [hXu_prod]; exact hXuh
  have hop : Fusion.stepsOp dc lw k vctx (Fusion.pairSteps c t u p a₃ r₆ r₇) =
      Fusion.eigP A + Fusion.eigM A * product lw tws := by
    rw [hB, ← Fusion.pair_op hAsq hXtsq hXusq hAXt hAXu hXtXu]
    simp only [Fusion.stepsOp, Fusion.PStep.op, Fusion.pairSteps, Fusion.vWords_two hvc hvt,
      Fusion.vWords_one hvc, Fusion.vWords_one hvt, Fusion.vWords_two hvc hvu,
      Fusion.vWords_one hvu, Option.getD_some, Fusion.product_pair, hA_prod, hXt_prod, hXu_prod]
  /- The core, with `m = 32`: the gadget's eight branches against the source's `256`. -/
  refine simK_fusedCore E vcall qcall qcallOK hM hchecks hR hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree (yc := yc) (tws := tws) hvc hcd (Fusion.vWords_two hvt hvu) htws hyct'
    hkc (by rw [hB]; exact hinv hXtsq hXusq hXtXu) (by rw [hB]; exact hherm hXth hXuh hXtXu)
    hwidth₁ hwidth₂ hw0 (p.ports ++ [a₃]) (p.records ++ [r₆, r₇]) hmir' 32 (by norm_num) _ ?_ hq
  intro s ω Rx hfix hsq
  have hfix' := hfix.killSrcs
    (Fusion.stepsPorts_ge (dc := dc) (lw := lw) vctx (Fusion.pairSteps c t u p a₃ r₆ r₇))
  have hlA : (ω.killSrcs (Fusion.stepsPorts dc lw vctx (Fusion.pairSteps c t u p a₃ r₆ r₇))).Lifts
      A A := (ω.killSrcs _).lifts_wireOp (hfix' yc.val yc.isLt hcd) _
  have hG : (ω.killSrcs (Fusion.stepsPorts dc lw vctx (Fusion.pairSteps c t u p a₃ r₆ r₇))).Lifts
      (Fusion.eigP A + Fusion.eigM A * product lw tws)
      (Fusion.eigP A + Fusion.eigM A * product lw tws) :=
    (ω.killSrcs _).lifts_add (Fusion.lifts_eigP hlA)
      ((ω.killSrcs _).lifts_mul (Fusion.lifts_eigM hlA) (hfix'.lifts htws))
  refine ⟨Fusion.stepsPorts dc lw vctx (Fusion.pairSteps c t u p a₃ r₆ r₇),
    Fusion.stepsBranches dc lw k vctx (Fusion.pairSteps c t u p a₃ r₆ r₇) s, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨ops, a, ra, rb, u', hm, hya⟩ := Fusion.stepsPorts_mem vctx _ y hy
    simp only [Fusion.pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hm
    have ha : a ∈ p.ports ++ [a₃] := by
      rcases hm with h | h | h | h | h <;>
        simp only [Fusion.PStep.inj.injEq, reduceCtorEq] at h
      · exact hmP _ (Or.inl h.2.1)
      · exact hmP _ (Or.inr (Or.inl h.2.1))
      · exact hmP _ (Or.inr (Or.inr (Or.inl h.2.1)))
      · exact hmP _ (Or.inr (Or.inr (Or.inr h.2.1)))
    exact ⟨a, ha, by rw [hya, hpe a ha]⟩
  · exact Fusion.steps_run vctx _ hsteps s
  · rw [Fusion.stepsBranches_length vctx _ hsteps s]
    simp [Fusion.injCount, Fusion.pairSteps, Fusion.PStep.injs]
  · intro s' hs'
    rw [Fusion.stepsBranches_view vctx _ hsteps ω s Rx hfix hsq s' hs', hop, Wiring.view_smul,
      (ω.killSrcs _).lifts_conj hG ((ω.killSrcs _).lifts_conjTranspose hG)]
    congr 1
    simp only [Fusion.injCount, Fusion.pairSteps, Fusion.PStep.injs]
    norm_num
  · intro s' hs' reg i hi
    refine Fusion.stepsBranches_records vctx _ s reg i (fun st hst hc' ↦ ?_) s' hs'
    simp only [Fusion.pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
    have key : ∀ x ∈ p.records ++ [r₆, r₇], (i, reg) = (vctx.eval x.idx, x.reg) → False :=
      fun x hx h ↦ hi x hx ⟨(Prod.mk.inj h).2, by rw [hre x hx]; exact (Prod.mk.inj h).1⟩
    rcases hst with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fusion.PStep.cells, List.mem_cons, List.not_mem_nil, or_false] at hc'
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inl rfl)) h
      · exact key _ (hmR _ (Or.inr (Or.inl rfl))) h
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inl rfl)))) h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) h
    · rcases hc' with h | h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) h
      · exact key _ (hmR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) h

end FormalRV.Compile.Passes.Layout
