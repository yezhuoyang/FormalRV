import FormalRV.Descent.Passes.CczLeaf.AndRef
import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.QParamPPM.JunkForget

/-!
# From the AND form back to the source

`CcxClean S C`: on every input of `S`, the state that reaches each Toffoli leaf
`BaseUCom.CCX a b t` of `C` has its target `t` at `|0⟩` (`SuppAt`).  The state that reaches a leaf
is the input run through everything before it; a measurement hands each branch its projected,
unnormalized state.  `andRef_elim`: an AND refinement of a command whose Toffoli targets are clean
on `S` has the command's channel on every input of `S`, exactly, because a measured reset of a
`|0⟩` wire is the identity (`JunkForget.resetAt_clean`).

`CleanTriple Z C Z'`: on the states whose wires `Z` are `|0⟩`, `C`'s Toffoli targets are clean,
and `C` takes them to states whose wires `Z'` are `|0⟩` (a `Hoare.Triple`); its rules (`skip`,
`useq`, `meas`, the leaves `embedU`, `unitary`, `ccx`, `cnot`, the folds of loops, weakening) are
how a clean-target premise is established on a concrete command.  A command without Toffoli leaves
(`NoCcx`) is clean on every set.

`endpoint_spec_and`: the endpoint of the AND form, a source contract, and the clean-target premise
on the contract's `assumes` give the printed artifact the approximate contract of the source, by
`endpointR_spec`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.MeasureResetCore (SuppAt suppAt_add suppAt_proj_other)
open FormalRV.QParamSpecPPM.Junk (CleanOn ComFresh suppAt_c_eval_of_fresh)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open Matrix

section Clean

variable {dim : Nat}

/-- **The Toffoli targets of a command are clean on a set of inputs.** -/
def CcxClean : (DensityMat dim → Prop) → BaseCom dim → Prop
  | _, .cskip => True
  | S, .embedU u => ∀ a b t, u = BaseUCom.CCX a b t → ∀ ρ, S ρ → SuppAt dim t false ρ
  | S, .useq A B => CcxClean S A ∧ CcxClean (fun σ ↦ ∃ ρ, S ρ ∧ σ = c_eval A ρ) B
  | S, .meas n A B =>
      CcxClean (fun σ ↦ ∃ ρ, S ρ ∧
          σ = BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ) A ∧
        CcxClean (fun σ ↦ ∃ ρ, S ρ ∧
          σ = BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ) B

/-- Fewer inputs, still clean. -/
theorem CcxClean.mono : ∀ (C : BaseCom dim) {S S' : DensityMat dim → Prop},
    CcxClean S C → (∀ ρ, S' ρ → S ρ) → CcxClean S' C
  | .cskip, _, _, _, _ => trivial
  | .embedU _, _, _, h, hs => fun a b t hu ρ hρ ↦ h a b t hu ρ (hs ρ hρ)
  | .useq A B, _, _, h, hs =>
      ⟨CcxClean.mono A h.1 hs, CcxClean.mono B h.2 (fun _ ⟨ρ, hρ, e⟩ ↦ ⟨ρ, hs ρ hρ, e⟩)⟩
  | .meas _ A B, _, _, h, hs =>
      ⟨CcxClean.mono A h.1 (fun _ ⟨ρ, hρ, e⟩ ↦ ⟨ρ, hs ρ hρ, e⟩),
        CcxClean.mono B h.2 (fun _ ⟨ρ, hρ, e⟩ ↦ ⟨ρ, hs ρ hρ, e⟩)⟩

/-- **A command without Toffoli leaves.** -/
def NoCcx : BaseCom dim → Prop
  | .cskip => True
  | .embedU u => ∀ a b t, u ≠ BaseUCom.CCX a b t
  | .useq A B => NoCcx A ∧ NoCcx B
  | .meas _ A B => NoCcx A ∧ NoCcx B

/-- A command without Toffoli leaves has clean Toffoli targets on every set of inputs. -/
theorem ccxClean_of_noCcx : ∀ (C : BaseCom dim) (S : DensityMat dim → Prop), NoCcx C →
    CcxClean S C
  | .cskip, _, _ => trivial
  | .embedU _, _, h => fun a b t hu ↦ absurd hu (h a b t)
  | .useq A B, _, h => ⟨ccxClean_of_noCcx A _ h.1, ccxClean_of_noCcx B _ h.2⟩
  | .meas _ A B, _, h => ⟨ccxClean_of_noCcx A _ h.1, ccxClean_of_noCcx B _ h.2⟩

/-- **The elimination of the AND refinement.**  An AND refinement of a command whose Toffoli
targets are clean on `S` has the command's channel on every input of `S`. -/
theorem andRef_elim {Cs Ci : BaseCom dim} (h : AndRef Cs Ci) :
    ∀ {S : DensityMat dim → Prop}, CcxClean S Cs → ∀ ρ, S ρ → c_eval Ci ρ = c_eval Cs ρ := by
  induction h with
  | skip => intro _ _ _ _; rfl
  | useq _ _ ihA ihB =>
    intro S hc ρ hρ
    simp only [c_eval_useq]
    rw [ihA hc.1 ρ hρ, ihB hc.2 _ ⟨ρ, hρ, rfl⟩]
  | meas n _ _ ihA ihB =>
    intro S hc ρ hρ
    simp only [c_eval_meas]
    rw [ihA hc.1 _ ⟨ρ, hρ, rfl⟩, ihB hc.2 _ ⟨ρ, hρ, rfl⟩]
  | leaf => intro _ _ _ _; rfl
  | reset a b t =>
    intro S hc ρ hρ
    simp only [c_eval_useq]
    rw [JunkForget.resetAt_clean dim t ρ (hc a b t rfl ρ hρ)]

/-! ## Establishing the premise: wire sets kept at `|0⟩` -/

/-- **A clean-target triple**: on every state whose wires `Z` are `|0⟩` the Toffoli targets of
`C` are clean, and `C` takes such a state to one whose wires `Z'` are `|0⟩` (a `Hoare.Triple`). -/
def CleanTriple (Z : List Nat) (C : BaseCom dim) (Z' : List Nat) : Prop :=
  CcxClean (CleanOn dim Z) C ∧ Triple (CleanOn dim Z) C (CleanOn dim Z')

/-- A clean-target triple gives the premise on every set of inputs whose wires `Z` are `|0⟩`. -/
theorem CleanTriple.ccxClean {Z Z' : List Nat} {C : BaseCom dim} (h : CleanTriple Z C Z')
    {S : DensityMat dim → Prop} (hS : ∀ ρ, S ρ → CleanOn dim Z ρ) : CcxClean S C :=
  CcxClean.mono C h.1 hS

theorem CleanTriple.skip {Z Z' : List Nat} (h : ∀ w ∈ Z', w ∈ Z) :
    CleanTriple Z (Com.cskip : BaseCom dim) Z' :=
  ⟨trivial, fun _ hρ w hw ↦ hρ w (h w hw)⟩

theorem CleanTriple.useq {Z Z₁ Z₂ : List Nat} {A B : BaseCom dim} (hA : CleanTriple Z A Z₁)
    (hB : CleanTriple Z₁ B Z₂) : CleanTriple Z (Com.useq A B) Z₂ :=
  ⟨⟨hA.1, CcxClean.mono B hB.1 (fun _ ⟨ρ, hρ, e⟩ ↦ e ▸ hA.2 ρ hρ)⟩,
    fun ρ hρ ↦ by simpa only [c_eval_useq] using! hB.2 _ (hA.2 ρ hρ)⟩

/-- A measurement of `n`: each branch starts from the wires of `Zb`, which avoid `n`. -/
theorem CleanTriple.meas {Z Zb Z' : List Nat} {n : Nat} {A B : BaseCom dim}
    (hb : ∀ w ∈ Zb, w ∈ Z ∧ w ≠ n) (hA : CleanTriple Zb A Z') (hB : CleanTriple Zb B Z') :
    CleanTriple Z (Com.meas n A B) Z' := by
  have hbr : ∀ (b : Bool) (ρ : DensityMat dim), CleanOn dim Z ρ →
      CleanOn dim Zb (BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b)ᴴ) := by
    intro b ρ hρ w hw
    rw [BaseUCom.proj_conjTranspose]
    exact suppAt_proj_other (hb w hw).2.symm b (hρ w (hb w hw).1)
  refine ⟨⟨CcxClean.mono A hA.1 (fun _ ⟨ρ, hρ, e⟩ ↦ e ▸ hbr true ρ hρ),
    CcxClean.mono B hB.1 (fun _ ⟨ρ, hρ, e⟩ ↦ e ▸ hbr false ρ hρ)⟩, fun ρ hρ w hw ↦ ?_⟩
  rw [c_eval_meas]
  exact suppAt_add (hA.2 _ (hbr true ρ hρ) w hw) (hB.2 _ (hbr false ρ hρ) w hw)

/-- A unitary leaf: a Toffoli finds its target in `Z`, and every wire kept is in `Z`, in range,
and untouched by the leaf. -/
theorem CleanTriple.embedU {Z Z' : List Nat} {u : BaseUCom dim}
    (hccx : ∀ a b t, u = BaseUCom.CCX a b t → t ∈ Z)
    (hkeep : ∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ BaseUCom.is_fresh w u) :
    CleanTriple Z (Com.embedU u) Z' :=
  ⟨fun a b t hu _ hρ ↦ hρ t (hccx a b t hu), fun _ hρ w hw ↦
    suppAt_c_eval_of_fresh (hkeep w hw).2.1 (Com.embedU u) (hkeep w hw).2.2 (hρ w (hkeep w hw).1)⟩

/-- A unitary leaf that is not a Toffoli, fresh on the kept wires. -/
theorem CleanTriple.unitary {Z Z' : List Nat} {u : BaseUCom dim}
    (hn : ∀ a b t, u ≠ BaseUCom.CCX a b t)
    (hkeep : ∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ BaseUCom.is_fresh w u) :
    CleanTriple Z (Com.embedU u) Z' :=
  CleanTriple.embedU (fun a b t hu ↦ absurd hu (hn a b t)) hkeep

/-- A Toffoli whose target is in `Z`; the kept wires avoid its three wires. -/
theorem CleanTriple.ccx {Z Z' : List Nat} {a b t : Nat} (ht : t ∈ Z)
    (hkeep : ∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ w ≠ a ∧ w ≠ b ∧ w ≠ t) :
    CleanTriple Z (Com.embedU (BaseUCom.CCX a b t) : BaseCom dim) Z' :=
  CleanTriple.embedU (fun _ _ _ he ↦ CCX_target_inj he ▸ ht) (fun w hw ↦
    ⟨(hkeep w hw).1, (hkeep w hw).2.1, BaseUCom.fresh_CCX_mp w a b t (hkeep w hw).2.2.1
      (hkeep w hw).2.2.2.1 (hkeep w hw).2.2.2.2⟩)

/-- A `CNOT`; the kept wires avoid its two wires. -/
theorem CleanTriple.cnot {Z Z' : List Nat} {u v : Nat}
    (hkeep : ∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ w ≠ u ∧ w ≠ v) :
    CleanTriple Z (Com.embedU (BaseUCom.CNOT u v) : BaseCom dim) Z' :=
  CleanTriple.unitary (CNOT_ne_CCX u v) (fun w hw ↦
    ⟨(hkeep w hw).1, (hkeep w hw).2.1, (hkeep w hw).2.2.1, (hkeep w hw).2.2.2⟩)

theorem CleanTriple.weaken {Z Z₀ Z' Z₁ : List Nat} {C : BaseCom dim} (h : CleanTriple Z C Z')
    (h₀ : ∀ w ∈ Z, w ∈ Z₀) (h₁ : ∀ w ∈ Z₁, w ∈ Z') : CleanTriple Z₀ C Z₁ :=
  ⟨h.ccxClean (fun _ hρ w hw ↦ hρ w (h₀ w hw)),
    fun ρ hρ w hw ↦ h.2 ρ (fun v hv ↦ hρ v (h₀ v hv)) w (h₁ w hw)⟩

/-- A command without Toffoli leaves that is fresh on the kept wires. -/
theorem CleanTriple.of_noCcx {Z Z' : List Nat} {C : BaseCom dim} (hn : NoCcx C)
    (hkeep : ∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ ComFresh w C) : CleanTriple Z C Z' :=
  ⟨ccxClean_of_noCcx C _ hn, fun _ hρ w hw ↦
    suppAt_c_eval_of_fresh (hkeep w hw).2.1 C (hkeep w hw).2.2 (hρ w (hkeep w hw).1)⟩

/-- The ascending fold of a loop, with an invariant wire set. -/
theorem CleanTriple.foldl {Z : List Nat} (X : Nat → BaseCom dim) : ∀ (ks : List Nat)
    (S₀ : BaseCom dim), CleanTriple Z S₀ Z → (∀ k ∈ ks, CleanTriple Z (X k) Z) →
      CleanTriple Z (ks.foldl (fun acc k ↦ Com.useq acc (X k)) S₀) Z
  | [], _, h, _ => h
  | k :: ks, _, h, hk =>
      CleanTriple.foldl X ks _ (h.useq (hk k (by simp))) (fun j hj ↦ hk j (by simp [hj]))

/-- The head-first fold of a loop, with an invariant wire set. -/
theorem CleanTriple.foldr {Z : List Nat} (X : Nat → BaseCom dim) : ∀ (ks : List Nat),
    (∀ k ∈ ks, CleanTriple Z (X k) Z) →
      CleanTriple Z (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip) Z
  | [], _ => CleanTriple.skip (fun _ h ↦ h)
  | k :: ks, hk => (hk k (by simp)).useq (CleanTriple.foldr X ks (fun j hj ↦ hk j (by simp [hj])))

end Clean

/-! ## The artifact meets the source's specification -/

/-- **The AND form's artifact meets the source's specification.**  When the endpoint of the AND
form holds, every execution of the source body meets a parsed specification, and on the valid
inputs that meet its `assumes` the Toffoli targets of every execution are clean, the printed
artifact meets the approximate contract within the synthesis budget of its instantiation, at every
fuel whose footprint fits the layout. -/
theorem endpoint_spec_and {gs : GadgetEnv} {policy : Synthesis.Policy}
    {eps : Synthesis.Request → ℝ} {genvC : PPMGadgetEnv} {ae : ArrEnv}
    {dim D Bmax Rmax ab mb ma : Nat} {env : VarEnv} {c : Circ} {T : QParamPPMAST}
    (hE : EndpointR policy eps genvC ae dim D Bmax Rmax ab mb ma (AndL gs ae dim) env c T)
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {ctx : Ctx}
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 c Cs → SemanticAt b de fuel ctx dim Cs)
    (hclean : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 c Cs →
      CcxClean (fun ρ ↦ ValidState ρ ∧ StateAssertionHolds de fuel ctx dim b.assumes ρ) Cs)
    (f F sites r : Nat)
    (hfit : groundFit policy (printedLib genvC) f F ae ab mb ma env (printed T) = some (sites, r))
    (hB : sites ≤ Bmax) (hR : r ≤ Rmax) :
    ∃ (actual : BaseCom dim) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy (printedLib genvC) f F ae dim ab mb ma env (printed T) = some actual ∧
      inst (printedLib genvC) ae f env (printed T) = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt b de fuel ctx dim D (pool ma mb (mb + r)) ε actual :=
  endpointR_spec hE r (fun _ ⟨Cs, hg, href⟩ ↦ ⟨Cs, hsrc Cs hg, fun ρ hv ha _ ↦
    andRef_elim href (hclean Cs hg) ρ ⟨hv, ha⟩⟩) f F sites hfit hB hR

#verify_clean andRef_elim
#verify_clean CleanTriple.meas
#verify_clean CleanTriple.foldl
#verify_clean endpoint_spec_and

end FormalRV.Descent.Passes
