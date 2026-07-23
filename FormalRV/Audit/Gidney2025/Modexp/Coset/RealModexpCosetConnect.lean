/-
  FormalRV.Audit.Gidney2025.RealModexpCosetConnect
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- CONNECTING the paper-faithful per-prime coset
  step (`perPrimeStepCoset`) to (B3) the contribution bound `Tf j v < trunc` for
  the paper's TRUNCATED table, and (B1) the route-retarget delivering the residue
  to `loop4ModNStep`'s FIXED stride-2 address register `ulookup_address_idx`.

  ## Where this fits

  `RealModexpPerPrimeCoset.perPrimeStepCoset_accumulator_reduced` (:151) is the KEY
  LEMMA: the composed step lands the accumulator EXACTLY `(acc0 + Tf j v) % trunc`
  IN-BAND, modulo three carried side-conditions:
    (B1) `haddr` -- the residue is DELIVERED to `ulookup_address_idx i = 1 + 2*i`;
    (B2) the loop4 clean-wire base on the post-route state;
    (B3) `hTv : Tf j v < trunc`.

  This module discharges B3 (via a REDUCED table) and B1 (via a RETARGETED route),
  both as GENERIC, REUSABLE lemmas.

  ## B3 -- the contribution bound (`crtMulTableNat` is NOT reduced; the paper's is)

  `RealModexpGap1TableWeld.crtMulTableNat p j v = v * crtBasis p j` (:351) is the
  RAW (untruncated) product -- it is NOT `< trunc` in general (fuzz: 854024/1.6M raw
  entries exceed trunc).  The paper's per-bit-window table entries are the RESIDUE
  `[u_j << k] mod L mod (N >> t)` -- i.e. REDUCED mod `trunc = N >> t`.  We define
  the reduced table `crtMulTableTrunc p trunc j v := (crtMulTableNat p j v) % trunc`
  and prove `crtMulTableTrunc j v < trunc` trivially by `Nat.mod_lt`.  Reducing each
  contribution mod `trunc` BEFORE the mod-`trunc` accumulate is IDEMPOTENT (fuzz: 0
  mismatch over 1.6M contributions), formalized here by `Nat.add_mod` so the reduced
  table computes the SAME coset residue as the raw table -- the truncation is
  faithful, not a change of value.

  ## B1 -- the route-retarget (dense stride-1 source -> stride-2 address register)

  `perPrimeStepCoset` uses `routeResidue_to_loop4Addr wE wM w addrBase` whose
  destination is DENSE stride-1 `addrBase + i`, but `loop4ModNStep` reads the FIXED
  STRIDE-2 register `ulookup_address_idx i = 1 + 2*i` (interleaved with the AND
  ancillas at `1 + 2*i + 1`).  So the plain `addrBase`-instantiation does NOT hit the
  right wires.  We build the RETARGETED route `routeResidueToUlookupAddr` (a CX
  cascade whose destination map is EXACTLY `ulookup_address_idx`) and prove its
  delivery `routeResidueToUlookupAddr_delivers` as a THIN instantiation of the
  GENERIC `routeAcc_moves_bits` (which is destination-map-agnostic).  The stride-2
  destinations are pairwise distinct and disjoint from both each other's AND ancillas
  and the source (fuzz: 0 collision over 100k widths).

  No `sorry`, no `admit`, no `native_decide`, no new `axiom`, no new resource
  counter.  ASCII-only comments.  READ-ONLY reuse of `crtMulTableNat`/`crtBasis`
  (RealModexpGap1TableWeld), `routeAcc`/`routeAcc_moves_bits`/`loop3YBase`
  (RealModexpAssembly), `ulookup_address_idx` (UnaryLookup), `decodeReg`.
-/
import FormalRV.Audit.Gidney2025.Modexp.Coset.RealModexpPerPrimeCoset
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpGap1TableWeld

namespace FormalRV.Audit.Gidney2025.RealModexpCosetConnect

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpLoop4ModN
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld

noncomputable section

/-! ## B3 -- the TRUNCATED table and its contribution bound. -/

/-- **The paper's TRUNCATED CRT multiplier table** `Tf_trunc j v = (v * crtBasis p j) % trunc`.
    The paper (main.tex eq:comp_v + the `>> t` truncation optimisation) stores each per-bit-window
    coefficient REDUCED mod `trunc = N >> t`.  This is `crtMulTableNat` (the raw `v * crtBasis`)
    post-reduced mod `trunc`.  Generic in the prime tuple `p`, the truncated modulus `trunc`, the
    window index `j` and the residue value `v` -- so every window/prime reuses it. -/
noncomputable def crtMulTableTrunc {t : Nat} (p : Fin t → Nat) (trunc : Nat) : Nat → Nat → Nat :=
  fun j v => crtMulTableNat p j v % trunc

/-- **★ B3 -- THE CONTRIBUTION BOUND `Tf_trunc j v < trunc` (paper's reduced table).**
    Every entry of the TRUNCATED table is `< trunc` unconditionally (`Nat.mod_lt`), given
    `0 < trunc`.  This is EXACTLY the `hTv` side-condition of
    `perPrimeStepCoset_accumulator_reduced` (:157), discharged for the paper's reduced table.
    The RAW `crtMulTableNat` does NOT satisfy this (its entries `v * crtBasis` are unbounded);
    the truncation `% trunc` is the paper's `>> t` optimisation and makes the bound free. -/
theorem crtMulTableTrunc_lt {t : Nat} (p : Fin t → Nat) (trunc : Nat) (htrunc : 0 < trunc)
    (j v : Nat) : crtMulTableTrunc p trunc j v < trunc := by
  unfold crtMulTableTrunc
  exact Nat.mod_lt _ htrunc

/-- **★ B3 (faithfulness) -- REDUCING the table entry mod `trunc` does NOT change the coset
    accumulate.**  The mod-`trunc` step `(acc + crtMulTableTrunc j v) % trunc` equals the raw
    `(acc + crtMulTableNat j v) % trunc` -- so replacing the raw table by the reduced table in
    the paper-faithful accumulate is value-preserving.  (Fuzz-validated: 0 mismatch over 1.6M
    contributions.)  Proof: `Nat.add_mod` twice + `Nat.mod_mod_of_dvd`/idempotence via
    `Nat.add_mod`. -/
theorem crtMulTableTrunc_accumulate_eq {t : Nat} (p : Fin t → Nat) (trunc : Nat)
    (acc j v : Nat) :
    (acc + crtMulTableTrunc p trunc j v) % trunc = (acc + crtMulTableNat p j v) % trunc := by
  unfold crtMulTableTrunc
  rw [Nat.add_mod acc (crtMulTableNat p j v % trunc), Nat.mod_mod_of_dvd _ (dvd_refl trunc),
    ← Nat.add_mod]

/-! ## B1 -- the RETARGETED route to the fixed stride-2 address register. -/

/-- **★ B1 -- THE RETARGETED loop3 -> loop4ModNStep RESIDUE ROUTE.**  A CX cascade copying
    loop3's y-register (residue, dense stride-1 at `loop3YBase wE wM w`) into
    `loop4ModNStep`'s FIXED stride-2 address register `ulookup_address_idx i = 1 + 2*i`
    (interleaved with the AND ancillas at `1 + 2*i + 1`), for `w` bits.  UNLIKE
    `routeResidue_to_loop4Addr` (dense stride-1 destination `addrBase + i`), this hits the
    exact wires `loop4ModNStep` reads.  Toffoli-free (a CX cascade).  A thin `routeAcc`
    instance with destination map `ulookup_address_idx`. -/
def routeResidueToUlookupAddr (wE wM w : Nat) : Gate :=
  routeAcc (fun i => loop3YBase wE wM w + i) (fun i => ulookup_address_idx i) w

/-- The retargeted residue route is Toffoli-free (a CX cascade). -/
theorem routeResidueToUlookupAddr_toffoli (wE wM w : Nat) :
    Gate.tcount (routeResidueToUlookupAddr wE wM w) = 0 := by
  unfold routeResidueToUlookupAddr
  exact routeAcc_toffoli _ _ _

/-- **★ B1 -- THE RETARGETED ROUTE DELIVERS THE RESIDUE TO `ulookup_address_idx` (`haddr`).**
    From a state `f` whose loop3 y-register holds `v` bit-by-bit (`hsrcbit` -- supplied by
    loop3's `ExpModNStepInvFramed` (F-in) via the dense `encodeReg` read), whose stride-2
    address register is CLEAN (`hdstclean`), and with the source disjoint from the address
    register (`hsep` -- guaranteed by `hq : 2*w < q_start` since `loop3YBase` sits above the
    accumulator while `ulookup_address_idx i = 1 + 2*i < 2*w`), the route places `v` at the
    STRIDE-2 reader: for every `i < w`,

        (route f) (ulookup_address_idx i) = v.testBit i

    which is EXACTLY the `haddr` side-condition of `perPrimeStepCoset_accumulator_reduced`
    (:163).  The stride-2 destinations `1 + 2*i` are pairwise distinct and disjoint from the
    AND ancillas `1 + 2*i + 1` automatically (parity), and `routeAcc_moves_bits` is
    destination-map-agnostic so it delivers to `ulookup_address_idx` with no new work.
    Generic in `wE wM w`; reused for every prime.  NOTE: the shared low-wire address register
    must be UNCOMPUTED between primes in the fold (the route is a CX cascade whose inverse
    clears it) -- a fold-composition concern named in the report, NOT needed for a single
    step here. -/
theorem routeResidueToUlookupAddr_delivers
    (wE wM w v : Nat) (f : Nat → Bool)
    (hsrcbit : ∀ i, i < w → f (loop3YBase wE wM w + i) = v.testBit i)
    (hdstclean : ∀ i, i < w → f (ulookup_address_idx i) = false)
    (hsep : ∀ a b, a < w → b < w →
      loop3YBase wE wM w + a ≠ ulookup_address_idx b) :
    ∀ i, i < w →
      Gate.applyNat (routeResidueToUlookupAddr wE wM w) f (ulookup_address_idx i)
        = v.testBit i := by
  intro i hi
  -- stride-2 destinations are pairwise distinct (parity): 1+2a = 1+2b -> a = b.
  have hdinj : ∀ a b, a < w → b < w → a ≠ b →
      ulookup_address_idx a ≠ ulookup_address_idx b := by
    intro a b _ _ hne
    simp only [ulookup_address_idx]; omega
  unfold routeResidueToUlookupAddr
  exact routeAcc_moves_bits (fun i => loop3YBase wE wM w + i)
    (fun i => ulookup_address_idx i) w f v hsrcbit hdstclean hdinj hsep i hi

/-- **★ B1 -- THE RETARGETED ROUTE FRAMES OFF non-address wires.**  On any wire `p` OUTSIDE
    the stride-2 destination range `{ulookup_address_idx i | i < w}` the route is the IDENTITY
    (a CX cascade only writes its `w` targets).  This carries loop4's OTHER clean facts (ctrl,
    AND ancillas at `1+2*i+1`, accumulator, carry, flag) through the route unchanged, provided
    they are disjoint from the destination range (`hp`).  Reuses `applyNat_cx_cascade_frame`. -/
theorem routeResidueToUlookupAddr_frame
    (wE wM w : Nat) (f : Nat → Bool) (p : Nat)
    (hp : ∀ i, i < w → p ≠ ulookup_address_idx i) :
    Gate.applyNat (routeResidueToUlookupAddr wE wM w) f p = f p := by
  unfold routeResidueToUlookupAddr routeAcc
  exact applyNat_cx_cascade_frame (fun i => loop3YBase wE wM w + i)
    (fun i => ulookup_address_idx i) f w p hp

/-! ## Non-vacuity witnesses (the hypothesis bundles are inhabited). -/

/-- **★ B3 non-vacuity.**  At a NON-DEGENERATE config (`t = 2`, primes `p = ![3,5]`, `trunc = 4`,
    a NONZERO residue value) the reduced table entry is a genuine `< 4` value: it is `< trunc`
    by `crtMulTableTrunc_lt`.  So the bound is not vacuous. -/
theorem crtMulTableTrunc_lt_witness :
    crtMulTableTrunc (t := 2) (![3, 5]) 4 1 3 < 4 :=
  crtMulTableTrunc_lt (![3, 5]) 4 (by decide) 1 3

/-- The explicit B1 witness state: residue `v = 5` (`bits 101`) placed on the loop3 y-register
    at `loop3YBase 0 0 3 = 1 + 0 + (2*3+1) = 8`, so wires `{8, 10}` set (bit0, bit2 of 5);
    the stride-2 address register `{1, 3, 5}` and everything else clean. -/
def routeWitnessState : Nat → Bool := fun p => p = 8 ∨ p = 10

/-- **★ B1 non-vacuity -- the retargeted route DELIVERS a NONZERO residue.**  With `wE=wM=0`,
    `w = 3`, `v = 5`, source at `loop3YBase 0 0 3 = 8` (dense stride-1 wires `8,9,10`), the
    route lands `v = 5`'s bits on `ulookup_address_idx {0,1,2} = {1,3,5}`.  The source `[8,11)`
    is disjoint from the stride-2 destination `{1,3,5}`.  Every hypothesis of
    `routeResidueToUlookupAddr_delivers` is discharged concretely -- so B1's delivery is
    NON-VACUOUS on a genuine nonzero residue. -/
theorem routeResidueToUlookupAddr_delivers_witness :
    ∀ i, i < 3 →
      Gate.applyNat (routeResidueToUlookupAddr 0 0 3) routeWitnessState
          (ulookup_address_idx i)
        = (5 : Nat).testBit i := by
  apply routeResidueToUlookupAddr_delivers 0 0 3 5 routeWitnessState
  · intro i hi
    -- source bits: loop3YBase 0 0 3 = 8; f 8 = testBit 5 0 = true, f 9 = testBit 5 1 = false,
    -- f 10 = testBit 5 2 = true.
    interval_cases i <;>
      (simp only [routeWitnessState, loop3YBase]; decide)
  · intro i hi
    interval_cases i <;> (simp only [routeWitnessState, ulookup_address_idx]; decide)
  · intro a b ha hb
    simp only [loop3YBase, ulookup_address_idx]
    interval_cases a <;> interval_cases b <;> decide

/-! ## Verification gates -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpCosetConnect.crtMulTableTrunc_lt
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCosetConnect.crtMulTableTrunc_accumulate_eq
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCosetConnect.routeResidueToUlookupAddr_delivers
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCosetConnect.routeResidueToUlookupAddr_frame
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCosetConnect.crtMulTableTrunc_lt_witness
#verify_clean FormalRV.Audit.Gidney2025.RealModexpCosetConnect.routeResidueToUlookupAddr_delivers_witness

end

end FormalRV.Audit.Gidney2025.RealModexpCosetConnect
