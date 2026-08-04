/-
  FormalRV.QEC.Parametric.Adversarial
  ───────────────────────────────────
  **ADVERSARIAL STUDY OF THE SYSCALL + VIRTUAL-QUBIT DESIGN.**

  The design claims: virtual qubits with no layout, routing and ancilla allocation delegated to an
  OS syscall, merge/split verified structurally by `LasProtocol`, resource counted from the emitted
  program.  For that to be SOUND there must actually EXIST a concrete OS — real gates, real layout —
  that realises every accepted program, and the reported resource must be a true accounting of that
  hardware program.

  This file attacks that claim.  **Four attacks succeed**, and each is exhibited as a theorem rather
  than described.  The conclusion is not that the design is wrong, but that `RoutingRealizable` as
  currently stated is far too weak to carry it, and §5 says what it must become.
-/
import FormalRV.QEC.Parametric.LasProtocol
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric.Adversarial

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.LasProtocol

/-! ## §1. ★ ATTACK 1 — the OS contract is satisfied by an OS that cannot exist.

`RoutingRealizable S := ∀ k d, 0 < k → 0 < d → 0 < S.ancillaPerMerge k d` says only that routing
costs SOMETHING.  It does not say a route EXISTS. -/

/-- An OS that grants exactly ONE ancilla qubit for any merge, over any number of patches, at any
distance. -/
def degenerateOS : RoutingSpec :=
  { name := "grants 1 qubit for everything"
    ancillaPerMerge := fun _ _ => 1
    roundsPerMerge := fun d => d }

/-- **ATTACK 1 SUCCEEDS.**  The degenerate OS satisfies the contract.  But a joint measurement over
`k` distance-`d` patches needs a seam of Θ(d) qubits per boundary it touches — one qubit cannot
route anything.  So the contract admits an OS with no physical realisation, and every downstream
resource number computed against it is fiction. -/
theorem attack1_degenerate_OS_satisfies_contract : RoutingRealizable degenerateOS := by
  intro k d _ hd
  exact Nat.one_pos

/-- ...and it satisfies the full obligation bundle too, not merely the realizability clause. -/
theorem attack1_degenerate_passes_RoutingSpecOK : RoutingSpecOK degenerateOS := by
  refine ⟨fun d => rfl, ?_, ?_⟩
  · intro k d _ _; exact Nat.one_pos
  · intro k₁ k₂ d _; exact Nat.le_refl 1

/-- The damage: it prices a 100-patch merge the same as a 1-patch merge. -/
theorem attack1_prices_everything_the_same :
    degenerateOS.ancillaPerMerge 1 25 = degenerateOS.ancillaPerMerge 100 25 := rfl

/-! ## §2. ★ ATTACK 2 — the cost model is DISTANCE-BLIND.

`ancillaPerMerge` takes only `(patches, d)`.  It never sees WHERE the patches are.  Under a real
layout, routing between distant patches costs Θ(manhattan · d), so a merge across the board is far
more expensive than a merge between neighbours — and the model charges the same. -/

def near : List IdxExpr := [.lit 0, .lit 1]
def far  : List IdxExpr := [.lit 0, .lit 1000000]

/-- **ATTACK 2 SUCCEEDS.**  A merge between adjacent patches and a merge across the whole board are
charged identically.  So the reported routing resource is an UNDER-count for any program whose
merges are not all local — and nothing in the design forces locality, because layout was removed. -/
theorem attack2_cost_ignores_distance (S : RoutingSpec) (d : Nat) :
    emittedRoutingPeak (oneSurgery S d none PKind.z near)
      = emittedRoutingPeak (oneSurgery S d none PKind.z far) := rfl

/-- The two merges are genuinely different operations — so this is not a distinction the model
merely chooses to ignore, it is one it CANNOT see. -/
theorem attack2_merges_are_different :
    emittedMerges (oneSurgery stripRouting 25 none PKind.z near)
      ≠ emittedMerges (oneSurgery stripRouting 25 none PKind.z far) := by decide

/-! ## §3. ★ ATTACK 3 — the protocol verifier accepts a merge on NOTHING.

`LasProtocol` checks the request/merge/split/release discipline.  It never inspects the merge's
patch list. -/

/-- **ATTACK 3 SUCCEEDS.**  A merge over the EMPTY patch set passes the protocol verifier: request
granted, seam opened, `d` rounds run, seam closed, grant released.  It measures nothing, consumes
routing, and is accepted. -/
theorem attack3_empty_merge_accepted :
    lasWellFormed [LSPhase.request ⟨none, 0, 1⟩, .merge PKind.z [], .extract 3,
                   .split, .release ⟨none, 0, 1⟩] = true := by decide

/-- **AND A SINGLE-PATCH "JOINT" MEASUREMENT TOO.**  A joint measurement needs ≥ 2 patches to be a
merge at all; a one-patch merge is a single-patch measurement wearing a seam's clothes. -/
theorem attack3_singleton_merge_accepted :
    lasWellFormed [LSPhase.request ⟨none, 0, 1⟩, .merge PKind.z [.lit 0], .extract 3,
                   .split, .release ⟨none, 0, 1⟩] = true := by decide

/-! ## §4. ★ ATTACK 4 — nothing bounds total demand against any device.

`HelperReq.routingWidth` is granted per statement.  No predicate anywhere relates the sum, or even
the peak, of granted routing to a finite board. -/

def hugeReq : HelperReq := ⟨none, 0, 1000000000⟩

/-- **ATTACK 4 SUCCEEDS.**  A program requesting a billion routing channels is protocol-conformant.
The verifier has no notion of a device, so it cannot reject a request no machine could serve. -/
theorem attack4_unbounded_request_accepted :
    lasWellFormed [LSPhase.request hugeReq, .merge PKind.z [.lit 0, .lit 1], .extract 3,
                   .split, .release hugeReq] = true := by decide

/-! ## §5. ⚠ WHAT SOUNDNESS ACTUALLY REQUIRES.

The attacks are not fatal to the architecture — delegating routing to an OS is right, and geometry
genuinely does not belong in a parametric compiler.  What they show is that the CONTRACT is a
placeholder.  To be sound it must assert realisability, not cost:

* **R1 — A ROUTE EXISTS.**  For every granted request there is a concrete set of physical qubits
  forming a connected region touching the correct boundary of each participating patch.  Today's
  clause (`0 < ancillaPerMerge`) is implied by this and does not imply it (§1).
* **R2 — COST REFLECTS GEOMETRY.**  `ancillaPerMerge` must depend on the patches' PLACEMENT, not
  only their number: `Θ(manhattan · d)`, not `k · d` (§2).  Either the syscall returns the realised
  cost, or the contract must assume locality (`CompactFor`) explicitly — and then locality is an
  assumption the compiler owes, not a free lunch.
* **R3 — MERGES ARE NON-DEGENERATE.**  A merge must span ≥ 2 patches and address a genuine logical
  operator (§3).  `LasProtocol` should reject `merge _ []` and `merge _ [x]`.
* **R4 — DEMAND IS BOUNDED BY A DEVICE.**  Peak granted routing + board qubits + factory qubits must
  fit a named machine (§4).  `GE2021Timing.Fits` does this for the board; nothing does it for
  routing grants.

**The honest status:** the syscall design is *architecturally* sound — a real OS doing real routing
on a real layout can realise these programs.  But the current contract does not PIN DOWN that OS, so
the soundness claim is not yet earned, and the resource numbers are a lower bound rather than an
accounting.  R2 is the one that changes the numbers: with non-local merges the routing figure is an
under-count, and by an unbounded factor.

## What is NOT attacked

`LasProtocol`'s six rejections stand — forgetting the syscall, dangling seams, leaked grants,
extraction with no seam, zero rounds, and overlapping seams are all genuinely caught (`LasProtocol`
§4).  The protocol layer does its job; it is the OS contract underneath that is unearned. -/

/-! ## §6. THE GATE. -/

#verify_clean attack1_degenerate_OS_satisfies_contract
#verify_clean attack1_degenerate_passes_RoutingSpecOK
#verify_clean attack1_prices_everything_the_same
#verify_clean attack2_cost_ignores_distance
#verify_clean attack2_merges_are_different
#verify_clean attack3_empty_merge_accepted
#verify_clean attack3_singleton_merge_accepted
#verify_clean attack4_unbounded_request_accepted

end FormalRV.QEC.Parametric.Adversarial
