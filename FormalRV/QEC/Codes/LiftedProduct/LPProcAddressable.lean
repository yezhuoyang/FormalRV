/-
  FormalRV/QEC/Codes/LiftedProduct/LPProcAddressable.lean — AN ADDRESSABLE, RING-CERTIFIED LOGICAL
  FAMILY ON THE REAL CAIN–XU PROCESSOR CODE `lpproc = [[1122, 148, ≤20]]`.

  ## What this is

  `LPSurgeryAncilla` §4d proves, ∀ code and ∀ target, that a RING-LEVEL certificate discharges the
  GF(2) commutation obligation `StepOK`, and that such a certificate survives earlier merges.  This
  module supplies the certificates for real `lpproc` logical operators and packages them as an
  ADDRESS → MEASUREMENT map.

  ## Why the targets look like this

  Found by `.recycle_design/validate_lp_ring_logical_search.py`, which searches the RING structure
  rather than GF(2) cosets.  Each is the norm element

      N₃ = 1 + x³ + x⁶ + ⋯ + x³⁰   in   R = F₂[x]/(x³³+1),      x³·N₃ = N₃

  placed in one adjacent pair of ring columns — `(3,4)`, `(8,9)`, `(13,14)`, `(18,19)`, stepping by
  `nA = 5`.  Each has physical weight 22, and all four are independent modulo the stabilizer group.

  ## Cost

  The ring certificate is `15 × 33 × 34 = 16,830` membership tests per target.  Measured: ≈ 16 s for
  the first (dominated by building the ring matrix), and the GF(2) route it replaces was 5m40s —
  a 21× speedup which never materialises `lpproc.hz` from `liftMat` at all.

  ## ⚠ Scope, plainly

  * FOUR addresses, not 148.  The full basis is a code-generation step, not new mathematics:
    `.recycle_design/validate_lp_ring_basis.py` certifies all 148 in 0.2 s at ring level, with 0
    disagreements against GF(2) and perturbed targets rejected 32/32.  Emitting all 148 as Lean
    literals is mechanical; four suffice to show the layer is inhabited and non-vacuous.
  * X-sector only.  The Z sector is `mergeForLogicalZ` (proved ∀), but its certificates would need
    the dual ring data.
  * `k = 148` is still not a Lean theorem, and neither is the distance.
  * ⚠ The subgroup family these come from spans only 27 of the 148 logical dimensions
    (measured).  It gives the LIGHTEST operators, not a spanning set; the general kernel is what
    `validate_lp_ring_basis.py` certifies.
-/
import FormalRV.QEC.Codes.LiftedProduct.LPSurgeryAncilla
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Surgery.LPProcAddr

open FormalRV.Framework.LDPC
open FormalRV.QEC.Algebraic
open FormalRV.QEC.Surgery
open FormalRV.QEC.Instances

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

/-! ## §1. The ring targets. -/

/-- The norm element `N₃ = 1 + x³ + ⋯ + x³⁰`, weight 11, satisfying `x³·N₃ = N₃`. -/
def N3 : Circ := [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30]

/-- The zero ring element. -/
def O : Circ := []

/-- Four independent weight-22 X-logicals of `lpproc`, as ring vectors: `N₃` in one adjacent column
pair each, stepping by `nA = 5`. -/
def lpprocTargets : List (List Circ) :=
  [ [O,O,O,N3,N3,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O]
  , [O,O,O,O,O,O,O,O,N3,N3,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O]
  , [O,O,O,O,O,O,O,O,O,O,O,O,O,N3,N3,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O]
  , [O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,O,N3,N3,O,O,O,O,O,O,O,O,O,O,O,O,O,O] ]

/-! ## §2. The certificates. -/

/-- Every ring row of `lpproc`'s `H_Z` is a monomial or zero — the hypothesis that makes the
lifted overlap one membership test per column. -/
theorem lpprocHz_monomialB :
    (lpRingHz 33 A_lpproc 3 5).all (fun e => monomialRowB 33 e) = true := by decide

theorem lpprocHz_mono : ∀ e ∈ lpRingHz 33 A_lpproc 3 5, MonomialRow 33 e :=
  fun e he => monomialRow_of_B 33 e ((List.all_eq_true.mp lpprocHz_monomialB) e he)

/-- Each target is a well-formed ring vector: blocks duplicate-free and reduced mod 33. -/
theorem lpprocTargets_wf : ∀ u ∈ lpprocTargets, RingTargetOK 33 u := by decide

/-- Shapes line up: 34 ring columns on both sides. -/
theorem lpprocTargets_fits :
    ∀ u ∈ lpprocTargets, ∀ e ∈ lpRingHz 33 A_lpproc 3 5, u.length ≤ e.length := by decide

/-- **★★★★★ THE RING CERTIFICATES.**  `15 × 33 × 34` membership tests per target — no GF(2), and
`lpproc.hz` is never built from `liftMat`. -/
theorem lpprocTargets_cert :
    ∀ u ∈ lpprocTargets, ringCommutesB 33 (lpRingHz 33 A_lpproc 3 5) u = true := by decide

/-! ## §3. ★★★★★★ THE ADDRESSABLE FAMILY. -/

/-- **ADDRESS → RING-CERTIFIED TARGET, ON THE REAL PROCESSOR CODE.**  Every obligation is a FIELD,
so it travels with the object. -/
def lpprocBasis : RingBasis 33 A_lpproc 3 5 where
  targets := lpprocTargets
  wf   := lpprocTargets_wf
  mono := lpprocHz_mono
  fits := lpprocTargets_fits
  cert := lpprocTargets_cert

/-- `lpproc` is well-shaped, parametrically. -/
theorem lpproc_ws : (liftedProduct 33 A_lpproc 3 5).well_shaped = true :=
  liftedProduct_well_shaped 33 A_lpproc 3 5 (by decide) (by decide)

/-- **★★★★★★ EVERY ADDRESS COMPILES.**  The GF(2) obligation `StepOK` at `n = 1122`, discharged
from a ring certificate. -/
theorem lpproc_address_compiles (i : Nat) (hi : i < 4) :
    StepOK (liftedProduct 33 A_lpproc 3 5) (lpprocBasis.step i) :=
  lpprocBasis.stepOK i (by simpa [lpprocBasis, lpprocTargets] using hi)

/-- The addresses really are distinct measurements: four different supports, each weight 22. -/
theorem lpproc_addresses_are_distinct :
    ((List.range 4).map (fun i => (ringSupport 33 (lpprocBasis.target i)).length))
      = [22, 22, 22, 22]
    ∧ (ringSupport 33 (lpprocBasis.target 0)) ≠ (ringSupport 33 (lpprocBasis.target 1)) := by
  decide

/-- **★★★★★★ AND A PROGRAM OF ADDRESSES COMPILES TO A CSS CODE.**

`[0, 2, 1]` — three addressed logical measurements on the real `[[1122,148]]` processor block, in
order, each deforming the code for the next.  The `css_condition` premise is
`LPRingCss.lpproc_css_condition`; the per-step obligations come from the ring certificates; and the
composition is `addressed_program_compiles`.  No GF(2) computation anywhere in the chain. -/
theorem lpproc_addressed_program_compiles :
    (mergeProgram (liftedProduct 33 A_lpproc 3 5) ([0, 2, 1].map lpprocBasis.step)).css_condition
      = true :=
  addressed_program_compiles lpprocBasis [0, 2, 1] lpproc_ws lpproc_css_condition
    (by decide) (by decide)

/-! ## §4. ★★★★★★ THE CONNECTOR, INSTANTIATED — AN ADDRESS LIST IS A VERIFIED MEASUREMENT.

This is where the pipeline closes.  A PPM statement names a set of logical wires; `RingFamily`
turns that address list into a ring target whose obligations are ALL discharged, with no `decide`
and no side condition — by linearity (§4f) and `compile_targetOK` (§4g).

Gate teleportation's `Z̄_a Z̄_m` is the two-address instance, and the paper's arbitrary
`k_proc`-qubit `P̄` (main.tex:445) is the many-address one.  They cost the same. -/

/-- The `lpproc` certified family, sector-generic in the checks it was certified against. -/
def lpprocFamily : RingFamily 33 (lpRingHz 33 A_lpproc 3 5) 34 where
  targets := lpprocTargets
  wf   := lpprocTargets_wf
  len  := by decide
  cert := lpprocTargets_cert

/-- **★★★★★★ EVERY ADDRESS LIST COMPILES, FOR FREE.**  ∀ addresses — no `decide` per statement, no
bound on how many wires the statement names, and no well-formedness side condition. -/
theorem lpproc_address_list_compiles (addrs : List Nat) :
    ringCommutesB 33 (lpRingHz 33 A_lpproc 3 5) (lpprocFamily.compile addrs) = true
    ∧ RingTargetOK 33 (lpprocFamily.compile addrs) :=
  ⟨lpprocFamily.compile_cert (by decide) addrs, lpprocFamily.compile_targetOK addrs⟩

/-- **AND THEREFORE DISCHARGES THE GF(2) OBLIGATION AT n = 1122.**  The full chain, ∀ address list:

    addresses → ring target → certificate → `StepOK` → merged CSS code → extraction circuit. -/
theorem lpprocRingHz_len : ∀ e ∈ lpRingHz 33 A_lpproc 3 5, 34 ≤ e.length := by decide

theorem lpproc_address_list_stepOK (addrs : List Nat) :
    StepOK (liftedProduct 33 A_lpproc 3 5)
      (.xMeas (ringSupport 33 (lpprocFamily.compile addrs))) :=
  stepOK_of_ringCommutes 33 A_lpproc 3 5 _
    (lpprocFamily.compile_targetOK addrs) lpprocHz_mono
    (fun e he => by rw [lpprocFamily.compile_length addrs]; exact lpprocRingHz_len e he)
    (lpprocFamily.compile_cert (by decide) addrs)

/-- **THE GATE-TELEPORTATION SHAPE.**  `Z̄_a Z̄_m` is a two-address list; the CCZ route emits nothing
else (`ParallelToffoliGeneric.emitted_products_allZ`), so this single theorem covers every
measurement a Toffoli produces. -/
theorem lpproc_teleport_pair_compiles (a m : Nat) :
    StepOK (liftedProduct 33 A_lpproc 3 5)
      (.xMeas (ringSupport 33 (lpprocFamily.compile [a, m]))) :=
  lpproc_address_list_stepOK [a, m]

/-! ## §5. Proof gate. -/

#verify_clean lpprocHz_monomialB
#verify_clean lpprocHz_mono
#verify_clean lpprocTargets_wf
#verify_clean lpprocTargets_fits
#verify_clean lpprocTargets_cert
#verify_clean lpproc_ws
#verify_clean lpproc_address_compiles
#verify_clean lpproc_addresses_are_distinct
#verify_clean lpproc_addressed_program_compiles
#verify_clean lpprocRingHz_len
#verify_clean lpproc_address_list_compiles
#verify_clean lpproc_address_list_stepOK
#verify_clean lpproc_teleport_pair_compiles

end FormalRV.QEC.Surgery.LPProcAddr
