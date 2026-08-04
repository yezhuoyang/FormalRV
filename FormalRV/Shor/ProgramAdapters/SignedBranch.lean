import FormalRV.Shor.ProgramAdapters.SignedGadgetClosures

/-!
# ★★★★★★ ONE ABSTRACTION FOR ALL 41 — unitary blocks and measured releases, same rule

## The measurement that forced this design

Of the 41 reachable gadgets, after inlining (`Circ.expand envD 7`):

    straight-line (sign-free, `Gate` route)     11
    phase-only, no measurement                   1     (`maskedPhaseFlips`)
    contains a measurement                      29
                                                --
                                                41

So the gadgets do NOT differ one by one — they differ by CLASS, and 29 of them are the same class.
Closing them one at a time would be writing the same three proofs forty times.  What is actually
needed is a single notion that a unitary block, a phase gadget and a measured release are all
instances of, and one composition rule that mixes them.

## The notion

    BranchAction A s m   ↔   ∀ f,  A · |f⟩ = (s · (-1)^(m.sg f)) • |m.pm f⟩

`A` is any operator, `s` a scalar, `m` the (sign, permutation) pair.  Three instances cover
everything in the paper's circuit:

| construct | `A` | `s` | `m.sg` | `m.pm` |
|---|---|---|---|---|
| unitary block | `uc_eval u` | `1` | the gadget's sign | `Gate.applyNat`, or the fold |
| release, `+` branch | `kPlus dim j` | `√2/2` | `fun _ => false` | `f[j := 0]` |
| release, `−` branch | `kMinus dim j` | `√2/2` | `fun f => f j` | `f[j := 0]` |

and `branchAction_comp` composes ANY two of them, with the signs accumulating by XOR through the
first map's permutation — the paper's vent accumulation, now covering measured and unmeasured
factors uniformly.

⇒ a whole gadget, per measurement-outcome record, is ONE `BranchAction`.  Phase-cleanliness is
`m.sg ≡ false` on the support, the same predicate as before, so `SignedMaskedState`'s `|ψ₂⟩`
theorem consumes it unchanged.

## Why this is a reduction and not another layer

`SignedBasisAction` is the `s = 1` case (`branchAction_of_signed`), so nothing above it is
re-proved; `kPlus`/`kMinus` come straight from `SignedReleaseKraus`, which came straight from
`Direct/Release.lean`'s existing Kraus operators.  The per-gadget work that remains is exactly one
thing — identify `m.pm` with the gadget's spec — and that is the gadget's OWN existing value
theorem, applied, not re-proved.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open Matrix

set_option autoImplicit false

/-! ## §1. THE NOTION -/

/-- **An operator that sends every basis vector to a scalar times a basis vector.**

The scalar is split as `s * (-1)^(m.sg f)`: `s` is branch-uniform (a measurement's amplitude), while
`m.sg` varies with the state (a phase kickback).  Keeping them apart is the whole point — only the
second can become a RELATIVE phase. -/
def BranchAction {dim : Nat} (A : Square dim) (s : ℂ) (m : SMap) : Prop :=
  ∀ f : Nat → Bool, A * f_to_vec dim f = (s * sgn (m.sg f)) • f_to_vec dim (m.pm f)

/-! ## §2. THE THREE INSTANCES -/

/-- A unitary block is the `s = 1` case. -/
theorem branchAction_of_signed {dim : Nat} {u : BaseUCom dim} {m : SMap} (h : SignedBy u m) :
    BranchAction (uc_eval u) 1 m := by
  intro f; rw [h f, one_mul]

/-- The release's `+` branch: resets the wire, no sign. -/
theorem branchAction_kPlus (dim j : Nat) (hj : j < dim) :
    BranchAction (FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kPlus dim j) relAmp
      ⟨fun _ => false, fun f => update f j false⟩ := by
  intro f; rw [kPlus_on_basis dim j hj f]; simp [sgn]

/-- The release's `−` branch: resets the wire AND kicks back `(-1)^(f j)`.

⚠ Same `s`, same `pm`, different `sg` from the `+` branch.  That is the entire content of Gidney's
measurement-based uncomputation, and it is why `s` and `sg` had to be separated. -/
theorem branchAction_kMinus (dim j : Nat) (hj : j < dim) :
    BranchAction (FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kMinus dim j) relAmp
      ⟨fun f => f j, fun f => update f j false⟩ := by
  intro f; rw [kMinus_on_basis dim j hj f]; simp [mul_comm]

/-! ## §3. ★★★★★★ THE ONE COMPOSITION RULE

`A` first, then `B`.  Scales multiply; signs XOR through `A`'s permutation.  This is the rule that
makes a measured gadget no harder than an unmeasured one. -/

theorem branchAction_comp {dim : Nat} {A B : Square dim} {s₁ s₂ : ℂ} {m₁ m₂ : SMap}
    (h₁ : BranchAction A s₁ m₁) (h₂ : BranchAction B s₂ m₂) :
    BranchAction (B * A) (s₁ * s₂) (m₁.comp m₂) := by
  intro f
  rw [Matrix.mul_assoc, h₁ f, Matrix.mul_smul, h₂ (m₁.pm f), smul_smul]
  congr 1
  show s₁ * sgn (m₁.sg f) * (s₂ * sgn (m₂.sg (m₁.pm f)))
      = s₁ * s₂ * sgn (xor (m₁.sg f) (m₂.sg (m₁.pm f)))
  rw [sgn_xor]; ring

/-- …and it folds, which is what a loop of cells needs. -/
theorem branchAction_foldl {dim : Nat} (Op : Nat → Square dim) (sc : Nat → ℂ) (M : Nat → SMap)
    (h : ∀ k, BranchAction (Op k) (sc k) (M k)) :
    ∀ (l : List Nat) (A₀ : Square dim) (s₀ : ℂ) (m₀ : SMap), BranchAction A₀ s₀ m₀ →
      BranchAction (l.foldl (fun a k => Op k * a) A₀)
        (l.foldl (fun t k => t * sc k) s₀)
        (l.foldl (fun a k => a.comp (M k)) m₀) := by
  intro l
  induction l with
  | nil => intro A₀ s₀ m₀ h₀; exact h₀
  | cons k ks ih =>
      intro A₀ s₀ m₀ h₀
      exact ih (Op k * A₀) (s₀ * sc k) (m₀.comp (M k)) (branchAction_comp h₀ (h k))

/-! ## §4. TRANSPORT TO A SUPERPOSITION, AND PHASE-CLEANLINESS

Identical in shape to `SignedBasisAction`'s §4/§5, but now valid for a MEASURED gadget too. -/

theorem branchAction_superposition {dim : Nat} {ι : Type} {A : Square dim} {s : ℂ} {m : SMap}
    (h : BranchAction A s m) (S : Finset ι) (x : ι → (Nat → Bool)) (α : ι → ℂ) :
    A * (∑ i ∈ S, α i • f_to_vec dim (x i))
      = ∑ i ∈ S, (s * sgn (m.sg (x i)) * α i) • f_to_vec dim (m.pm (x i)) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_smul, h (x i), smul_smul, mul_comm]

/-- **★★★★★★ THE PAYOFF, FOR MEASURED GADGETS TOO.**

A branch whose sign vanishes on the support transports the superposition with every amplitude scaled
by the SAME `s` — so no relative phase, exactly as in the unitary case.  `s` is a global factor
(the branch's amplitude) and cannot be a relative phase; `m.sg` is the only thing that could be, and
it is gone. -/
theorem branchAction_superposition_of_phaseClean {dim : Nat} {ι : Type} {A : Square dim} {s : ℂ}
    {m : SMap} (h : BranchAction A s m) (S : Finset ι) (x : ι → (Nat → Bool)) (α : ι → ℂ)
    (hclean : PhaseCleanOn m.sg S x) :
    A * (∑ i ∈ S, α i • f_to_vec dim (x i))
      = ∑ i ∈ S, (s * α i) • f_to_vec dim (m.pm (x i)) := by
  rw [branchAction_superposition h S x α]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hclean i hi, sgn_false, mul_one]

/-! ## §5. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: the composition really does mix a MEASURED factor with an UNMEASURED one — a
release followed by a `Z` — which is precisely the paper's release-then-vent pattern. -/
theorem branchAction_mixes_release_and_phase (dim j n : Nat) (hj : j < dim) (hn : n < dim) :
    BranchAction (uc_eval (BaseUCom.Z n : BaseUCom dim)
        * FormalRV.Shor.ProgramAdapters.Gidney2025.Release.kMinus dim j)
      (relAmp * 1)
      ((⟨fun f => f j, fun f => update f j false⟩ : SMap).comp ⟨fun f => f n, fun f => f⟩) :=
  branchAction_comp (branchAction_kMinus dim j hj)
    (branchAction_of_signed (signed_Z dim n hn))

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL — the two release branches have DIFFERENT `m.sg`.**

Same operator shape, same scale `relAmp`, same permutation `f[j := 0]` — and yet the `+` branch's
sign is `fun _ => false` while the `−` branch's is `fun f => f j`, which differs from it at any
state with wire `j` set.  So the sign field is carrying real information and `BranchAction` is not
collapsing the two branches. -/
theorem branch_signs_differ (j : Nat) (f : Nat → Bool) (hf : f j = true) :
    (⟨fun _ => false, fun g => update g j false⟩ : SMap).sg f
      ≠ (⟨fun g => g j, fun g => update g j false⟩ : SMap).sg f := by
  simp [hf]

#verify_clean branchAction_of_signed
#verify_clean branchAction_kPlus
#verify_clean branchAction_kMinus
#verify_clean branchAction_comp
#verify_clean branchAction_foldl
#verify_clean branchAction_superposition
#verify_clean branchAction_superposition_of_phaseClean
#verify_clean branchAction_mixes_release_and_phase
#verify_clean branch_signs_differ

end FormalRV.Shor.ProgramAdapters.SignedBasis
