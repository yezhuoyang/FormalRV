import FormalRV.Shor.ProgramAdapters.SignedObligationRegistry
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Value

/-!
# ★★★★★ THREE MORE GADGETS CLOSED — and the first one that genuinely needs `Pre`

## `finalCxCascade` and `accYSwapG` — the easy conversion

Both already had `SignedGadget` contracts (`SignedGadgetClosures2`) whose `π` is the action of a
VERIFIED gate (`cxCascade`, `WindowedModNShor.swapCascade`).  `GadgetCert.ofSignFree` takes them
straight through, and the registry entry follows.  Five lines each.

## `powerProduct` — where the `Pre` field starts earning its keep

`powerProduct` is the first gadget whose value theorem is NOT total.  `GE2021/Unlookup/Value.lean:449`
`ppBody_value` gives the pp band only:

    ∀ S < 2^k,  applyNat (ppBody …) f (ppBase + S) = ppSpec k (fun j => f (addrBase + j)) S

under three hypotheses — `1 ≤ k`, `addrBase + k ≤ ppBase`, and a CLEAN pp band.  There is no total
spec, and one cannot be stitched the way `loadConst`'s was: `ppBody_frame_below` is ONE-SIDED (it
rests on `WritesAbove`; there is no `WritesBelow`), so the off-band behaviour below the band is
simply not pinned anywhere in the repo.

That is not a defect in this module — it is what `GadgetCert` was designed for.  `Rel` is a RELATION
precisely so a gadget may under-specify, and `Pre` carries the clean-band condition that
`ppBody_value` actually needs.  So `powerProductCert` states exactly what is known and no more.

⚠ CONSEQUENCE, recorded because it will matter at assembly time: a certificate whose `Rel` does not
DETERMINE its output cannot be the last link fed to `ProgramSpec.hrel` (`cert_pm_eq` needs a
functional guarantee).  `powerProduct` may sit in the middle of a chain, where the next gadget's
`Pre` needs only the band — which is how the paper uses it — but it cannot close one.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.WindowedCircuit (cxCascade)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue

set_option autoImplicit false

/-! ## §1. `finalCxCascade` — π is the verified `cxCascade` gate's action -/

def finalCxCascadeCert (n : Nat) : GadgetCert :=
  GadgetCert.ofSignFree (Gate.applyNat (cxCascade (fun i => 3 * i) (fun i => 3 * i + 1) n))

theorem finalCxCascadeCert_rel (n : Nat) (f g : Nat → Bool) :
    (finalCxCascadeCert n).Rel f g
      ↔ g = Gate.applyNat (cxCascade (fun i => 3 * i) (fun i => 3 * i + 1) n) f := Iff.rfl

def finalCxCascadeClosed (n : Nat) : ClosedGadget where
  name := "finalCxCascade"
  cls := GadgetClass.signFree
  cert := finalCxCascadeCert n
  classOk := rfl

/-! ## §2. `accYSwapG` — π is the verified `swapCascade`'s action -/

def accYSwapGCert (bits aBase aStride yBase yStride : Nat) : GadgetCert :=
  GadgetCert.ofSignFree (Gate.applyNat (WindowedModNShor.swapCascade
    (fun i => aBase + aStride * i) (fun i => yBase + yStride * i) bits))

theorem accYSwapGCert_rel (bits aBase aStride yBase yStride : Nat) (f g : Nat → Bool) :
    (accYSwapGCert bits aBase aStride yBase yStride).Rel f g
      ↔ g = Gate.applyNat (WindowedModNShor.swapCascade
          (fun i => aBase + aStride * i) (fun i => yBase + yStride * i) bits) f := Iff.rfl

def accYSwapGClosed (bits aBase aStride yBase yStride : Nat) : ClosedGadget where
  name := "accYSwapG"
  cls := GadgetClass.signFree
  cert := accYSwapGCert bits aBase aStride yBase yStride
  classOk := rfl

/-! ## §3. ★★★★★ `powerProduct` — a PARTIAL certificate, honestly stated

`Pre` is the clean-band condition `ppBody_value` needs; `Rel` constrains only the pp band. -/

/-- **`powerProduct`'s certificate.**

* `Pre f` — the pp band starts clean.  This is `ppBody_value`'s `hclean`, now carried where a
  consumer can see it instead of being a loose hypothesis.
* `Rel f g` — on the pp band, the output is `ppSpec` of the address bits.  Nothing is claimed off the
  band, because nothing is known there (`ppBody_frame_below` is one-sided).

The `value` field is `ppBody_value` (`GE2021/Unlookup/Value.lean:449`), reused verbatim; the `phase`
field is `rfl`, because `powerProduct` is sign-free (registry: `classifyName "powerProduct" =
signFree`). -/
def powerProductCert (env : VarEnv) (k addrBase ppBase : Nat) (hk : 1 ≤ k)
    (hdisj : addrBase + k ≤ ppBase) : GadgetCert where
  map := ⟨fun _ => false,
          fun f => Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) f⟩
  Pre := fun f => ∀ S, S < 2 ^ k → f (ppBase + S) = false
  Rel := fun f g => ∀ S, S < 2 ^ k → g (ppBase + S) = ppSpec k (fun j => f (addrBase + j)) S
  value := fun f hf => ppBody_value env k addrBase ppBase hk hdisj f hf
  phase := fun _ _ => rfl

def powerProductClosed (env : VarEnv) (k addrBase ppBase : Nat) (hk : 1 ≤ k)
    (hdisj : addrBase + k ≤ ppBase) : ClosedGadget where
  name := "powerProduct"
  cls := GadgetClass.signFree
  cert := powerProductCert env k addrBase ppBase hk hdisj
  classOk := rfl

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- NON-VACUITY: `powerProduct`'s precondition is satisfiable — the all-clear state has a clean
band, so the certificate is not about the empty set. -/
theorem powerProductCert_pre_inhabited (env : VarEnv) (k addrBase ppBase : Nat) (hk : 1 ≤ k)
    (hdisj : addrBase + k ≤ ppBase) :
    (powerProductCert env k addrBase ppBase hk hdisj).Pre (fun _ => false) :=
  fun _ _ => rfl

/-- **★ `powerProduct`'s `Pre` IS LOAD-BEARING** — a state whose band is dirty is REJECTED, so the
clean-band condition is a real restriction and not decoration. -/
theorem powerProductCert_pre_rejects_dirty (env : VarEnv) (k addrBase ppBase : Nat) (hk : 1 ≤ k)
    (hdisj : addrBase + k ≤ ppBase) :
    ¬ (powerProductCert env k addrBase ppBase hk hdisj).Pre (fun _ => true) := by
  intro h
  have := h 0 (Nat.one_le_two_pow)
  simp at this

/-- **★ `powerProduct`'s `Rel` DOES NOT DETERMINE ITS OUTPUT** — two states agreeing on the pp band
but differing off it both satisfy the guarantee, so this certificate cannot be the last link of a
chain fed to `ProgramSpec.hrel`.  Recorded as a theorem so the limitation cannot be forgotten at
assembly time. -/
theorem powerProductCert_rel_underdetermines (env : VarEnv) (k addrBase ppBase : Nat) (hk : 1 ≤ k)
    (hdisj : addrBase + k ≤ ppBase) (f g : Nat → Bool)
    (hg : (powerProductCert env k addrBase ppBase hk hdisj).Rel f g) (w : Nat)
    (hw : ∀ S, S < 2 ^ k → w ≠ ppBase + S) :
    (powerProductCert env k addrBase ppBase hk hdisj).Rel f (update g w (!g w)) := by
  intro S hS
  have : ppBase + S ≠ w := fun h => hw S hS h.symm
  simpa [update, this] using hg S hS

/-- The three registry entries record the classes the frozen bodies actually have. -/
theorem newly_closed_classes :
    (finalCxCascadeClosed 3).cls = GadgetClass.signFree
      ∧ (accYSwapGClosed 3 0 3 1 3).cls = GadgetClass.signFree := by
  refine ⟨rfl, rfl⟩

#verify_clean finalCxCascadeCert_rel
#verify_clean accYSwapGCert_rel
#verify_clean powerProductCert_pre_inhabited
#verify_clean powerProductCert_pre_rejects_dirty
#verify_clean powerProductCert_rel_underdetermines
#verify_clean newly_closed_classes

end FormalRV.Shor.ProgramAdapters.SignedBasis
