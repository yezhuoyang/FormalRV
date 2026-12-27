import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunA3
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTelescoping
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeReq2

/-!
# Source values of the words the `gOnePrime` body computes

This module identifies the words the body computes with the source's values: the dlog word after the first
loop is the next prime's `dlogAfter` (`D1_value`), and the residue the third loop writes is `resAt`
(`py3_value`), under the source's value facts `OPVal`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gL1Req)
open HoareDlogTelescoping (weightedWindows iteration_telescopes)
open HoareDlogValues (dAtN dPrevN)
open HoareUnloop3Coherent (oldN)

/-- the source's `dlogAfter(i, y)` -/
noncomputable def dAf (TB : Tables) (v : String → Nat) (y : Nat) : Nat :=
  weightedWindows (v "W1") (v "w1") y (dPrevN TB (v "P") (v "W1") (v "w1") (v "i")) % 2 ^ v "D"

/-- the source's `dlogAfter(i + 1, y)` -/
noncomputable def dAf1 (TB : Tables) (v : String → Nat) (y : Nat) : Nat :=
  weightedWindows (v "W1") (v "w1") y (dAtN TB (v "P") (v "W1") (v "w1") (v "i")) % 2 ^ v "D"

/-- the first loop leaves the next prime's dlog word -/
theorem D1_value (F : Nat) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (cc1 : Ctx)
    (hv1 : ∀ s, cc1.lookupVar s = (w1v v s : ℂ))
    (ht1 : ∀ n, cc1.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT1 : TB.At cc1)
    (hr1 : ∀ α, SProp'.holds gDefs (HoareLoop1Contract.fuel F (w1v v))
      (HoareLoop1Contract.ampCtx cc1 (w1v v) α) gL1Req.requires)
    (y : Nat) (hy : y < 2 ^ v "m") :
    D1 v aenv (dAf TB v) y = dAf1 TB v y := by
  have hva := HoareLoop1Contract.ampCtx_values cc1 (w1v v) hv1 0
  have hta : ∀ k, (HoareLoop1Contract.ampCtx cc1 (w1v v) 0).lookupArr "Tanf" k =
      (arrAt aenv "Tanf" k : ℂ) := fun k ↦ by
    simpa [HoareLoop1Contract.ampCtx, Ctx.withVar, Ctx.lookupArr] using! ht1 k
  unfold D1
  rw [HoareLoop1Contract.dl_eq_accumulator F _ (w1v v) hva (hr1 0) aenv hta TB hT1 y (dAf TB v y) hy
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (v "W1") le_rfl]
  exact iteration_telescopes TB (v "W1") (v "P") (v "W1") (v "D") (v "w1") (v "i") y

/-- the source's value facts the third loop's residue rests on -/
structure OPVal (TB : Tables) (v : String → Nat) : Prop where
  pyl2 : ∀ x0 < (TB.pr (v "i") - 1) * 2 ^ (v "D" - v "cl"),
    HoareLoop2Coherent.valT (v "D") (v "cl") (TB.pr (v "i") - 1) x0 (v "D" - v "cl") %
      2 ^ v "cl" < 2 ^ (v "W3a" * v "w3")
  pyl3 : ∀ x0 < (TB.pr (v "i") - 1) * 2 ^ (v "D" - v "cl"),
    TB.gr (v "i") ^ (HoareLoop2Coherent.valT (v "D") (v "cl") (TB.pr (v "i") - 1) x0
      (v "D" - v "cl") % 2 ^ v "cl" % 2 ^ (v "W3a" * v "w3")) % TB.pr (v "i") =
      TB.gr (v "i") ^ x0 % TB.pr (v "i")
  dla : ∀ y < 2 ^ v "m", dAf1 TB v y < (TB.pr (v "i") - 1) * 2 ^ (v "D" - v "cl")

/-- the third loop's residue is `resAt(i, y)` -/
theorem py3_value (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (Vv : OPVal TB v) (N : OPNum v) (y : Nat)
    (hy : y < 2 ^ v "m") (hD1 : D1 v aenv (dAf TB v) y = dAf1 TB v y) :
    py3 TB v aenv (TB.pr (v "i") - 1) (dAf TB v) y = TB.gr (v "i") ^ dAf1 TB v y % TB.pr (v "i") := by
  have hx := Vv.dla y hy
  have e := Vv.pyl3 _ hx
  unfold py3 oldN E2
  rw [hD1, show (v "W3a" - 2 + 2) * v "w3" = v "W3a" * v "w3" by
    have := N.W3a2; congr 1; omega]
  rw [← e, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 N.w3cl)]

#verify_clean D1_value
#verify_clean py3_value

end FormalRV.Audit.Gidney2025.OnePrimeFramed
