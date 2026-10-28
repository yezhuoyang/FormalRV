import FormalRV.Compile.Passes.Layout.LayoutSoundFusedM
import FormalRV.Compile.Passes.Select.SelectLayoutBridge
import FormalRV.Compile.Passes.Fuse.FusionL

/-!
# L5 over a family table: the fused gates

The multi-family form of the fused-gate section of `FormalRV/Compile/Passes/Layout/LayoutSound.lean`: the same lemmas over a family table.

The leaf lemmas (`simK_measure`, `simK_rotate`, …) keep a plain `Protocol` `π`: the main theorem
instantiates it with the surgery's own protocol `πm.at target`.  The control lemmas take the
body's derivation over `LayoutM.Lays fams πm ck`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL PLayout PFam FusedGate Trio phiF phiO phiL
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
open FormalRV.Compile.Passes.Layout
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout} {dc lw k : Nat}
  {π π₁ π₂ π₃ : Protocol} {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

set_option maxHeartbeats 4000000 in
/-- **A-Fused is sound**: the lattice-surgery gate simulates ppmc's seventeen-leaf pattern. -/
theorem simK_fused (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (Γ : LState) {g : FusedGate} {c t : LFactor} {a₀ a₁ a₂ : IdxExpr}
    {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat} (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams)
    (hfree : opsFree [.data c, .data t, .port a₀ .z, .port a₁ .z, .port a₂ .z] = true)
    (hrec : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ srcFree r.idx) = true)
    (hdist : (sdistinct r₀ r₁ && sdistinct r₂ r₃ && sdistinct r₄ r₅) = true)
    (hports : (pdistinct a₀ a₁ && pdistinct a₀ a₂ && pdistinct a₁ a₂) = true)
    (hkind : c.lkind = .z ∧ t.lkind = (match g with | .cx => .x | .cz => .z))
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π₂.rounds * cksum ck (parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t])))
    (hw0 : 0 < w)
    (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)))
    (hq : QOK M qcallOK env (fusedBlockM π₁ π₂ c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w [a₀, a₁, a₂] [r₀, r₁, r₂, r₃, r₄, r₅])
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)))
      (runBody M qcall env (fusedBlockM π₁ π₂ c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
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
  set yc : Fin lw := ⟨dataWire N vctx c, hcl⟩ with hyc
  set yt : Fin lw := ⟨dataWire N vctx t, htl⟩ with hyt
  have hyct : yt ≠ yc := fun h ↦ hne (by have := congrArg Fin.val h; exact this.symm)
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  have hA_prod : product lw [(c.lkind, dataWire N vctx c)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  obtain ⟨U, hBU, hBsq, hBh⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      product lw [(t.lkind, dataWire N vctx t)] = wireOp lw yt U ∧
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
  have hts : ∀ f ∈ [t], f.lfam ∈ fams := fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ht
  have htws : Fusion.DataWords dc lw [(t.lkind, dataWire N vctx t)] :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact ⟨htd, htl⟩
  have hyct' : ∀ v ∈ [(t.lkind, dataWire N vctx t)], v.2 ≠ yc.val :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact fun h ↦ hyct (Fin.ext h)
  refine simK_fusedCore E vcall qcall qcallOK hM hchecks hR₁ hR₂ hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree₂ (yc := yc) hvc hcd (vWordsL_one hvt) htws hyct' hkc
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
  · have hrun := Fusion.runBase_three (k := 1) vctx [.data (phiF N lw c), .data (phiF N lw t)] [.data (phiF N lw c)] [.data (phiF N lw t)] false true true
      a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ _ _ _ (vWords_phi_of (ops := [.data c, .data t]) hwords) (vWords_phi_of (ops := [.data c]) (vWordsL_one hvc)) (vWords_phi_of (ops := [.data t]) (vWordsL_one hvt)) ha₀ ha₁
      ha₂ h01r h23r h45r s
    rw [Fusion.product_pair, hA_prod, hBU] at hrun
    refine ⟨_, hys, (leafL_run N dc lw vcall vctx _ s).trans hrun, (Fusion.injBranches_length ..).trans (by norm_num),
      fun s' hs' ↦ ?_, fun s' hs' reg i hi ↦
        Fusion.injBranches_records _ _ _ _ _ _ _ _ _ _ _ _ _ _ reg i (hkeep reg i hi) s' hs'⟩
    rw [h64]
    exact Fusion.cxBranches_view hAsq hBsq hAB hAh hBh hy01 hy02 hy12 (hoffA _ hdc₀)
      (hoffA _ hdc₁) (hoffA _ hdc₂) (hoffB _ hdc₀) (hoffB _ hdc₁) (hoffB _ hdc₂) (Fin.ext rfl)
      (Fin.ext rfl) (Fin.ext rfl) _ hAd hBd hsq s' hs'
  · have hrun := Fusion.runBase_three (k := 1) vctx [.data (phiF N lw c)] [.data (phiF N lw t)] [.data (phiF N lw c), .data (phiF N lw t)] true true false
      a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ _ _ _ (vWords_phi_of (ops := [.data c]) (vWordsL_one hvc)) (vWords_phi_of (ops := [.data t]) (vWordsL_one hvt)) (vWords_phi_of (ops := [.data c, .data t]) hwords) ha₀ ha₁
      ha₂ h01r h23r h45r s
    rw [Fusion.product_pair, hA_prod, hBU] at hrun
    refine ⟨_, hys, (leafL_run N dc lw vcall vctx _ s).trans hrun, (Fusion.injBranches_length ..).trans (by norm_num),
      fun s' hs' ↦ ?_, fun s' hs' reg i hi ↦
        Fusion.injBranches_records _ _ _ _ _ _ _ _ _ _ _ _ _ _ reg i (hkeep reg i hi) s' hs'⟩
    rw [h64]
    exact Fusion.czBranches_view hAsq hBsq hAB hAh hBh hy01 hy02 hy12 (hoffA _ hdc₀)
      (hoffA _ hdc₁) (hoffA _ hdc₂) (hoffB _ hdc₀) (hoffB _ hdc₁) (hoffB _ hdc₂) (Fin.ext rfl)
      (Fin.ext rfl) (Fin.ext rfl) _ hAd hBd hsq s' hs'

set_option maxHeartbeats 4000000 in
/-- **A-FusedH is sound**: the lattice-surgery `CZ` simulates ppmc's `H_t CX(c, t) H_t`. -/
theorem simK_fusedH (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (Γ : LState) {c t : LFactor} {h₁ p h₂ : Trio} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hfree : opsFree [.data c, .data t] = true)
    (hpfree : (h₁.ports ++ p.ports ++ h₂.ports).all srcFree = true)
    (hrec : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ srcFree r.idx) = true)
    (hdist : [h₁, p, h₂].all (fun h ↦
      sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) = true)
    (hports : [h₁, p, h₂].all (fun h ↦
      pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) = true)
    (hkind : c.lkind = .z ∧ t.lkind = .z)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = π₂.rounds * cksum ck (parentBlocks (env.target [ancillaFactor Γ.cur.logical .x, t])))
    (hw0 : 0 < w)
    (hmir : (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ !Γ.mirror.contains r.reg) =
      true)
    (hok : LeavesOK N dc lw callOK vctx (.leaf (.fusedH c t h₁ p h₂)))
    (hq : QOK M qcallOK env (fusedBlockM π₁ π₂ c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (h₁.ports ++ p.ports ++ h₂.ports)
        (h₁.records ++ p.records ++ h₂.records))
      (vevalBody (vLeafL N dc lw) vcall vctx (.leaf (.fusedH c t h₁ p h₂)))
      (runBody M qcall env (fusedBlockM π₁ π₂ c [t] Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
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
  set yc : Fin lw := ⟨dataWire N vctx c, hcl⟩ with hyc
  set yt : Fin lw := ⟨dataWire N vctx t, htl⟩ with hyt
  have hyct : yt ≠ yc := fun h ↦ hne (by have := congrArg Fin.val h; exact this.symm)
  have hZc : product lw [(c.lkind, dataWire N vctx c)] =
      wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [hkc]; exact Fusion.product_port .z yc
  have hZt : product lw [(t.lkind, dataWire N vctx t)] =
      wireOp lw yt (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [hkt]; exact Fusion.product_port .z yt
  have hXt : product lw [((FormalRV.PPM.Prog.PKind.x), dataWire N vctx t)] =
      wireOp lw yt (FormalRV.BQCode.Pauli.X).toMatrix := Fusion.product_port .x yt
  have hvx : vWordL N dc lw vctx (.data t.asX) =
      some (.x, dataWire N vctx t) := by
    simp only [vWordL, FormalRV.QParamQEC.Syntax.LFactor.asX] at hvt ⊢
    cases hN : N.lookup t.lfam with
    | none => rw [hN] at hvt; cases hvt
    | some nf =>
        rw [hN] at hvt
        simp only at hvt ⊢
        split_ifs at hvt with hh
        · rw [if_pos hh]; simp [dataWire, hN]
        all_goals first | done | (cases hvt)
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
  have hts : ∀ f ∈ [t], f.lfam ∈ fams := fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ht
  have htws : Fusion.DataWords dc lw [(t.lkind, dataWire N vctx t)] :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact ⟨htd, htl⟩
  have hyct' : ∀ v ∈ [(t.lkind, dataWire N vctx t)], v.2 ≠ yc.val :=
    fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact fun h ↦ hyct (Fin.ext h)
  refine simK_fusedCore E vcall qcall qcallOK hM hchecks hR₁ hR₂ hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree (yc := yc) hvc hcd (vWordsL_one hvt) htws hyct' hkc
    (by rw [hZt]; exact Fusion.wireOp_pauliZ_sq yt) (by rw [hZt]; exact Fusion.wireOp_pauliZ_herm yt)
    hwidth₁ hwidth₂ hw0 _ _ hmir' 32768 (by norm_num) _ ?_ hq
  intro s ω Rx hfix hsq
  have hωc : ω.src yc = some yc := hfix yc.val yc.isLt hcd
  have hωt : ω.src yt = some yt := hfix yt.val yt.isLt htd
  rw [hZt]
  have hrun := Fusion.runBase_fusedH (k := 1) vctx (phiF N lw c) (phiF N lw t) h₁ p h₂ (vWord_phi_of hvc) (vWord_phi_of hvt) (vWord_phi_asX hvx) hf₁ hfp hf₂
    (apart h₁ (Or.inl rfl)) (apart p (Or.inr (Or.inl rfl))) (apart h₂ (Or.inr (Or.inr rfl))) s
  rw [Fusion.product_pair, hZc, hZt, hXt] at hrun
  refine ⟨[y₆, y₇, y₈, y₃, y₄, y₅, y₀, y₁, y₂], _, hys, (leafL_run N dc lw vcall vctx _ s).trans hrun, ?_, fun s' hs' ↦ ?_,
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

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fused
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fusedH
