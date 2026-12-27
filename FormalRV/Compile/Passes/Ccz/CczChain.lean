import FormalRV.Compile.Passes.Ccz.CczTarget

/-!
# The teleported `CCZ`, run (docs §8.12): the branch indices

The branches of the seventeen statements of `cczPlan` are indexed by `cczJ`: the surgeries' outcomes
`ma mb mc`, the readouts' `sx sy sz`, and the outcomes of the fix-ups that fire (`ma`, `mb`, `mc`).
This module defines the indices (`cczJ6`, `cczJ`, `dep2`, `fxL`), proves them distinct and complete
(`cczJ_nodup`, `mem_cczJ`, `mem_cczJ_inv`), and the kernel facts of the chain (`KOK`, `KOK.seq`,
`andThen_assoc'`, `par_keep`). `CczChainM.cczPlan_sim` runs the chain as one kernel.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Select (VContext vWord vWords)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.PauliRotation (projHalf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open scoped Kronecker

/-! ## §1. The branch indices -/

/-- The teleportation's outcomes: `ma mb mc` of the surgeries, `sx sy sz` of the readouts. -/
abbrev I6 := ((((((Unit × Bool) × Bool) × Bool) × Bool) × Bool) × Bool)

/-- With the three fix-ups' outcomes. -/
abbrev I9 := ((I6 × (Bool × Bool × Bool)) × (Bool × Bool × Bool)) × (Bool × Bool × Bool)

def cma (m : I6) : Bool := m.1.1.1.1.1.2
def cmb (m : I6) : Bool := m.1.1.1.1.2
def cmc (m : I6) : Bool := m.1.1.1.2
def csx (m : I6) : Bool := m.1.1.2
def csy (m : I6) : Bool := m.1.2
def csz (m : I6) : Bool := m.2

/-- One more binary outcome. -/
def dep2 {ι : Type} (xs : List ι) : List (ι × Bool) :=
  xs.flatMap fun i ↦ [false, true].map (Prod.mk i)

/-- A fix-up's outcomes: all eight when it fires, else none. -/
def fxL (β : Bool) : List (Bool × Bool × Bool) := if β then fb3 else [(false, false, false)]

def cczJ6 : List I6 := dep2 (dep2 (dep2 (dep2 (dep2 (dep2 [()])))))

/-- **The teleported `CCZ`'s branches**, in the order its kernel lists them. -/
def cczJ : List I9 :=
  ((cczJ6.flatMap fun i ↦ (fxL (cma i)).map (Prod.mk i)).flatMap fun i ↦
    (fxL (cmb i.1)).map (Prod.mk i)).flatMap fun i ↦ (fxL (cmc i.1.1)).map (Prod.mk i)

theorem dep2_nodup {ι : Type} {xs : List ι} (h : xs.Nodup) : (dep2 xs).Nodup :=
  nodup_dep h (fun _ ↦ by decide)

theorem fxL_nodup (β : Bool) : (fxL β).Nodup := by
  cases β
  · simp [fxL]
  · exact fb3_nodup

theorem cczJ_nodup : cczJ.Nodup := by
  have h6 : cczJ6.Nodup := dep2_nodup (dep2_nodup (dep2_nodup (dep2_nodup (dep2_nodup
    (dep2_nodup (List.nodup_singleton ()))))))
  exact nodup_dep (nodup_dep (nodup_dep h6 (fun i ↦ fxL_nodup (cma i))) (fun i ↦ fxL_nodup _))
    (fun i ↦ fxL_nodup _)

theorem mem_fb3 (o : Bool × Bool × Bool) : o ∈ fb3 := by
  obtain ⟨a, β, e⟩ := o
  cases a <;> cases β <;> cases e <;> decide

theorem mem_cczJ6 (ma mb mc sx sy sz : Bool) :
    ((((((((), ma), mb), mc), sx), sy), sz) : I6) ∈ cczJ6 := by
  cases ma <;> cases mb <;> cases mc <;> cases sx <;> cases sy <;> cases sz <;> decide

/-- A branch index is one of `cczJ`'s when its fix-ups' outcomes vanish unless they fire. -/
theorem mem_cczJ (m : I6) (o₁ o₂ o₃ : Bool × Bool × Bool)
    (h₁ : cma m = false → o₁ = (false, false, false))
    (h₂ : cmb m = false → o₂ = (false, false, false))
    (h₃ : cmc m = false → o₃ = (false, false, false)) : (((m, o₁), o₂), o₃) ∈ cczJ := by
  obtain ⟨⟨⟨⟨⟨⟨u, ma⟩, mb⟩, mc⟩, sx⟩, sy⟩, sz⟩ := m
  have hm := mem_cczJ6 ma mb mc sx sy sz
  have hfx : ∀ (β : Bool) (o : Bool × Bool × Bool), (β = false → o = (false, false, false)) →
      o ∈ fxL β := by
    intro β o h
    cases β
    · simp [fxL, h rfl]
    · exact mem_fb3 o
  simp only [cczJ, List.mem_flatMap, List.mem_map]
  exact ⟨((((((((u, ma), mb), mc), sx), sy), sz), o₁), o₂), ⟨(((((((u, ma), mb), mc), sx), sy), sz),
    o₁), ⟨_, hm, o₁, hfx _ _ h₁, rfl⟩, o₂, hfx _ _ h₂, rfl⟩, o₃, hfx _ _ h₃, rfl⟩

theorem mem_cczJ_inv {j : I9} (hj : j ∈ cczJ) :
    (cma j.1.1.1 = false → j.1.1.2 = (false, false, false)) ∧
    (cmb j.1.1.1 = false → j.1.2 = (false, false, false)) ∧
    (cmc j.1.1.1 = false → j.2 = (false, false, false)) := by
  simp only [cczJ, List.mem_flatMap, List.mem_map] at hj
  obtain ⟨j₂, ⟨j₁, ⟨m, -, o₁, ho₁, rfl⟩, o₂, ho₂, rfl⟩, o₃, ho₃, rfl⟩ := hj
  have hfx : ∀ (β : Bool) (o : Bool × Bool × Bool), o ∈ fxL β → β = false →
      o = (false, false, false) := by
    intro β o ho hβ
    subst hβ
    simpa [fxL] using! ho
  exact ⟨hfx _ _ ho₁, hfx _ _ ho₂, hfx _ _ ho₃⟩

/-! ## §2. The chain -/

section chain

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat}

variable (E : Encoding M fam dc lw k) (qcall : CallAlgebra (Fin (2 ^ width)))
  (qcallOK : Env → String → List IdxExpr → Prop)

variable (M) in
/-- The program runs as the kernel on idle branches, the kernel keeps them idle, and is
additive. -/
def KOK (env : Env) (q : Prog) (K : Kernel (Fin (2 ^ width))) : Prop :=
  ImplementsOn (fun c ↦ c.seam = .idle) (runBody M qcall env q) K ∧
    Carries K (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) ∧ K.Additive

theorem KOK.seq {env : Env} {a b : Prog} {Ka Kb : Kernel (Fin (2 ^ width))}
    (ha : KOK M qcall env a Ka) (hb : KOK M qcall env b Kb) :
    KOK M qcall env (.seq a b) (Ka.andThen Kb) :=
  ⟨implementsOn_seq M env qcall ha.1 hb.1 ha.2.1, carries_andThen ha.2.1 hb.2.1,
    Kernel.andThen_additive ha.2.2 hb.2.2⟩

theorem andThen_assoc' (K J L : Kernel (Fin (2 ^ width))) :
    (K.andThen J).andThen L = K.andThen (J.andThen L) := by
  funext c
  simp only [Kernel.andThen, List.flatMap_assoc, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def]

theorem par_keep {r r' : Nat → Bool} {lo hi : Nat} (h : ∀ j, j < hi → r' j = r j) :
    parity r' lo hi = parity r lo hi :=
  parity_congr r r' lo hi (fun j _ hj ↦ h j hj)

end chain

end FormalRV.Compile.Passes.Layout
