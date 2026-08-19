/-
  Exercise.Spec.MeasAdderClassical — ★★★★★★ **`measAdder_classical_S` IS CLOSED.**

  `MeasAdderState.lean` reduced `hS` to `measAdder_classical_S` — a statement about the bit
  function `vAll j` with no `Circ`, no `BaseCom`, no `c_eval`, no `pureOf` and no `dim` in it.
  This file discharges it, and therefore `hS`, `hNmoves` and `hA`'s per-branch half.

  ★★ THE WELD, AND WHY IT IS NOT THE ONE THE HANDOFF PREDICTED.
  `MeasAdderState` §S7 predicted that the measured reverse sweep and the UNITARY one
  "agree iff the carry-clearance invariant holds at each fire point", and pointed at
  `FormalRV/Shor/MeasuredAdderCarryPhys.lean` §B for that invariant.  **That is the invariant the
  QUANTUM (off-diagonal / phase) column needs, not this one.**  On the VALUE column the agreement
  is UNCONDITIONAL, and it is already a shipped theorem:

    `FormalRV.Arithmetic.MeasuredAdder.gidneyMeasFullReverse_rt`
      : ∀ n f q, (∀ m, q ≠ carry_idx m) →
          EGate.applyNat (gidneyMeasFullReverse (n+2)) f q = gidney_full_reverse_post_state (n+2) f q

  The reason is a FRAME argument, not an invariant: reverse step `i` writes only `carry i`
  (and `read/target (i+1)`), and every LATER step reads only `carry (i-1)`, `carry (i-1)`'s
  neighbours and `read/target` at indices `≤ i` — never `carry i`.  So replacing
  `CCX(read i, target i, carry i)` by `carry i := 0` can never be observed at a read/target
  output.  The carry-clearance invariant is what makes the two agree ON THE CARRY WIRE, and that
  is exactly the wire `S` does not read.

  ⇒ §W1 shows `vMFirst`/`vMInt`/`vMLast` ARE `EGate.applyNat` of the shipped measured cells
  (`update_idem` on the uncompute site), §W2 folds the three into
  `EGate.applyNat (gidneyMeasFullReverse (j+2))`, and §W3 hands off to the shipped chain.

  ★★ THE SECOND HALF IS LOCALITY, AND IT IS LOAD-BEARING.
  `measAdder_classical_S` quantifies over an ARBITRARY `f` that agrees with the canonical
  `adder_input_F (j+2) a b` only BELOW `3(j+2)` — deliberately, so the gadget can be called from
  inside a bigger register (`measAdder_S`'s frame clause is the point).  The shipped chain is
  proved only AT `adder_input_F`.  §L is the bridge: every index `vAll j` reads or writes is
  `< 3(j+2)`, so `vAll j` is both FRAMED (fixes everything `≥ 3(j+2)` — that is `S`'s third
  clause, verbatim) and CONGRUENT (agreement below the band is preserved).  Without it the
  headline would be about `adder_input_F` and the frame clause would be unproved.
-/
import Exercise.Spec.MeasAdderState
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderDef
import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.InputEval
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.Correctness
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000

-- ⚠ A `theorem SENTINEL : (1:Nat) = 2 := rfl` sat here for every verification run of this file
-- and ERRORED every time; it is removed only so the shipped file is EXIT=0.

namespace Exercise.Spec.MeasAdder

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open Exercise.Programs (measAdder)

/-! ## §W1. THE THREE MEASURED REVERSE CELLS ARE THE SHIPPED ONES

`vMFirst` / `vMInt i` / `vMLast i` were read off the `Circ` program in `MeasAdderState` §S3.
`gidneyMeasFirstReverse` / `gidneyMeasInteriorReverse i` / `gidneyMeasLastReverse i` were read off
the `EGate` model in `MeasuredAdderDef` §1.  They are the same function.  The only step that is
not `rfl` is `update_idem`: the shipped cell writes the CCX result into the carry and then clears
it; the `Circ` cell just clears it. -/

theorem vMFirst_eq_applyNat (f : Nat → Bool) :
    vMFirst f = EGate.applyNat gidneyMeasFirstReverse f := by
  rw [gidneyMeasFirstReverse_eq]
  simp only [gidney_first_bit_reverse_post_state, update_idem]
  rfl

theorem vMInt_eq_applyNat (i : Nat) (f : Nat → Bool) :
    vMInt i f = EGate.applyNat (gidneyMeasInteriorReverse i) f := by
  rw [gidneyMeasInteriorReverse_eq]
  simp only [vMInt, relA, cxA, gidney_interior_bit_reverse_post_state, update_idem]
  rfl

theorem vMLast_eq_applyNat (i : Nat) (f : Nat → Bool) :
    vMLast i f = EGate.applyNat (gidneyMeasLastReverse i) f := by
  rw [gidneyMeasLastReverse_eq]
  simp only [vMLast, relA, cxA, gidney_last_bit_reverse_post_state, update_idem]
  rfl

/-! ## §W2. THE WHOLE MEASURED REVERSE SWEEP -/

/-- Peeling the TOP index off the descending interior segment. -/
theorem vRevSeg_succ_peel (j : Nat) :
    ∀ m, vRevSeg (j+1) (m+1) = fun f => vRevSeg j m (vMInt (j+1) f) := by
  intro m
  induction m with
  | zero => rfl
  | succ p ih =>
      funext f
      show vMInt (j+1-(p+1)) (vRevSeg (j+1) (p+1) f) = _
      rw [ih]
      show _ = vMInt (j - p) (vRevSeg j p (vMInt (j+1) f))
      rw [show j+1-(p+1) = j - p from by omega]

theorem vRevSeg_eq_applyNat : ∀ (j : Nat) (f : Nat → Bool),
    vMFirst (vRevSeg j j f) = EGate.applyNat (gidneyMeasPropReverse (j+1)) f := by
  intro j
  induction j with
  | zero => intro f; exact vMFirst_eq_applyNat f
  | succ m ih =>
      intro f
      show vMFirst (vRevSeg (m+1) (m+1) f) = EGate.applyNat (gidneyMeasPropReverse (m+2)) f
      rw [vRevSeg_succ_peel m m]
      show _ = EGate.applyNat (gidneyMeasPropReverse (m+1))
        (EGate.applyNat (gidneyMeasInteriorReverse (m+1)) f)
      rw [← vMInt_eq_applyNat, ih]

/-- **★★★★★ THE WELD.**  The `Circ` program's measured reverse sweep IS the shipped `EGate`
measured full reverse cascade, on the nose, at every width and every state. -/
theorem measured_reverse_eq_applyNat (j : Nat) (f : Nat → Bool) :
    vMFirst (vRevSeg j j (vMLast (j+1) f)) = EGate.applyNat (gidneyMeasFullReverse (j+2)) f := by
  show _ = EGate.applyNat (gidneyMeasPropReverse (j+1))
    (EGate.applyNat (gidneyMeasLastReverse (j+1)) f)
  rw [← vMLast_eq_applyNat, vRevSeg_eq_applyNat]

/-! ## §W3. `vAll` AGREES WITH THE UNITARY CHAIN ON EVERY NON-CARRY WIRE -/

/-- **★★★★★★ THE MEASURED PROGRAM AND THE PROVED UNITARY ADDER AGREE, UNCONDITIONALLY, OFF THE
CARRY WIRES.**  No carry-clearance hypothesis: the difference is confined to the carry wire the
step releases, and nothing downstream reads it. -/
theorem vAll_eq_unitary_off_carry (j : Nat) (f : Nat → Bool) (q : Nat)
    (hq : ∀ m, q ≠ carry_idx m) :
    vAll j f q
      = gidney_full_reverse_post_state (j+2)
          (gidney_final_cx_cascade_post_state (j+2)
            (gidney_forward_faithful_full_post_state (j+2) f)) q := by
  rw [vAll_is_measured_reverse_of_the_invariant_state j f, measured_reverse_eq_applyNat]
  exact gidneyMeasFullReverse_rt j _ q hq

/-! ## §L. LOCALITY — the band `[0, 3(j+2))` is the whole footprint

Two properties, both needed and neither implying the other:
* `Frm B F` — `F` fixes every index `≥ B`.  This IS `measAdder_S`'s frame clause.
* `Cng B F` — `F` maps inputs agreeing below `B` to outputs agreeing below `B`.  This is what
  transports the shipped chain (proved only at `adder_input_F`) to the arbitrary `f` the spec
  quantifies over. -/

def Frm (B : Nat) (F : (Nat → Bool) → (Nat → Bool)) : Prop := ∀ f k, B ≤ k → F f k = f k

def Cng (B : Nat) (F : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∀ f g, (∀ k, k < B → f k = g k) → ∀ k, k < B → F f k = F g k

theorem Frm_cxA {B : Nat} (x y : Nat) (hy : y < B) : Frm B (cxA x y) := by
  intro f k hk
  exact update_neq _ _ _ _ (by omega)

theorem Cng_cxA {B : Nat} (x y : Nat) (hx : x < B) (hy : y < B) : Cng B (cxA x y) := by
  intro f g h k hk
  show update f y _ k = update g y _ k
  by_cases hky : k = y
  · rw [hky, update_eq, update_eq, h y hy, h x hx]
  · rw [update_neq _ _ _ _ hky, update_neq _ _ _ _ hky]
    exact h k hk

theorem Frm_ccxA {B : Nat} (x y z : Nat) (hz : z < B) : Frm B (ccxA x y z) := by
  intro f k hk
  exact update_neq _ _ _ _ (by omega)

theorem Cng_ccxA {B : Nat} (x y z : Nat) (hx : x < B) (hy : y < B) (hz : z < B) :
    Cng B (ccxA x y z) := by
  intro f g h k hk
  show update f z _ k = update g z _ k
  by_cases hkz : k = z
  · rw [hkz, update_eq, update_eq, h z hz, h x hx, h y hy]
  · rw [update_neq _ _ _ _ hkz, update_neq _ _ _ _ hkz]
    exact h k hk

theorem Frm_relA {B : Nat} (w : Nat) (hw : w < B) : Frm B (relA w) := by
  intro f k hk
  exact update_neq _ _ _ _ (by omega)

theorem Cng_relA {B : Nat} (w : Nat) : Cng B (relA w) := by
  intro f g h k hk
  show update f w _ k = update g w _ k
  by_cases hkw : k = w
  · subst hkw; rw [update_eq, update_eq]
  · rw [update_neq _ _ _ _ hkw, update_neq _ _ _ _ hkw]; exact h k hk

/-! ### §L1. The leaves of `MeasAdderState` §S3, band-checked one by one -/

theorem Frm_vFirst {B : Nat} (h : 4 < B) : Frm B vFirst := by
  intro f k hk
  show cxA 2 4 (cxA 2 3 (ccxA 0 1 2 f)) k = f k
  rw [Frm_cxA (B := B) 2 4 (by omega) _ k hk, Frm_cxA (B := B) 2 3 (by omega) _ k hk,
    Frm_ccxA (B := B) 0 1 2 (by omega) _ k hk]

theorem Cng_vFirst {B : Nat} (h : 4 < B) : Cng B vFirst := by
  intro f g hfg
  exact Cng_cxA 2 4 (by omega) (by omega) _ _
    (Cng_cxA 2 3 (by omega) (by omega) _ _
      (Cng_ccxA 0 1 2 (by omega) (by omega) (by omega) f g hfg))

theorem Frm_vInt {B : Nat} (i : Nat) (h : 3*i+4 < B) : Frm B (vInt i) := by
  intro f k hk
  show cxA (3*i+2) (3*(i+1)+1) (cxA (3*i+2) (3*(i+1))
    (cxA (3*(i-1)+2) (3*i+2) (ccxA (3*i) (3*i+1) (3*i+2) f))) k = f k
  rw [Frm_cxA (B := B) (3*i+2) (3*(i+1)+1) (by omega) _ k hk,
    Frm_cxA (B := B) (3*i+2) (3*(i+1)) (by omega) _ k hk,
    Frm_cxA (B := B) (3*(i-1)+2) (3*i+2) (by omega) _ k hk,
    Frm_ccxA (B := B) (3*i) (3*i+1) (3*i+2) (by omega) _ k hk]

theorem Cng_vInt {B : Nat} (i : Nat) (h : 3*i+4 < B) : Cng B (vInt i) := by
  intro f g hfg
  exact Cng_cxA (3*i+2) (3*(i+1)+1) (by omega) (by omega) _ _
    (Cng_cxA (3*i+2) (3*(i+1)) (by omega) (by omega) _ _
      (Cng_cxA (3*(i-1)+2) (3*i+2) (by omega) (by omega) _ _
        (Cng_ccxA (3*i) (3*i+1) (3*i+2) (by omega) (by omega) (by omega) f g hfg)))

theorem Frm_vLast {B : Nat} (i : Nat) (h : 3*i+2 < B) : Frm B (vLast i) := by
  intro f k hk
  show cxA (3*(i-1)+2) (3*i+2) (ccxA (3*i) (3*i+1) (3*i+2) f) k = f k
  rw [Frm_cxA (B := B) (3*(i-1)+2) (3*i+2) (by omega) _ k hk,
    Frm_ccxA (B := B) (3*i) (3*i+1) (3*i+2) (by omega) _ k hk]

theorem Cng_vLast {B : Nat} (i : Nat) (h : 3*i+2 < B) : Cng B (vLast i) := by
  intro f g hfg
  exact Cng_cxA (3*(i-1)+2) (3*i+2) (by omega) (by omega) _ _
    (Cng_ccxA (3*i) (3*i+1) (3*i+2) (by omega) (by omega) (by omega) f g hfg)

theorem Frm_vMFirst {B : Nat} (h : 4 < B) : Frm B vMFirst := by
  intro f k hk
  show relA 2 (cxA 2 3 (cxA 2 4 f)) k = f k
  rw [Frm_relA (B := B) 2 (by omega) _ k hk, Frm_cxA (B := B) 2 3 (by omega) _ k hk,
    Frm_cxA (B := B) 2 4 (by omega) _ k hk]

theorem Cng_vMFirst {B : Nat} (h : 4 < B) : Cng B vMFirst := by
  intro f g hfg
  exact Cng_relA 2 _ _
    (Cng_cxA 2 3 (by omega) (by omega) _ _ (Cng_cxA 2 4 (by omega) (by omega) f g hfg))

theorem Frm_vMLast {B : Nat} (i : Nat) (h : 3*i+2 < B) : Frm B (vMLast i) := by
  intro f k hk
  show relA (3*i+2) (cxA (3*(i-1)+2) (3*i+2) f) k = f k
  rw [Frm_relA (B := B) (3*i+2) (by omega) _ k hk,
    Frm_cxA (B := B) (3*(i-1)+2) (3*i+2) (by omega) _ k hk]

theorem Cng_vMLast {B : Nat} (i : Nat) (h : 3*i+2 < B) : Cng B (vMLast i) := by
  intro f g hfg
  exact Cng_relA (3*i+2) _ _ (Cng_cxA (3*(i-1)+2) (3*i+2) (by omega) (by omega) f g hfg)

theorem Frm_vMInt {B : Nat} (i : Nat) (h : 3*i+4 < B) : Frm B (vMInt i) := by
  intro f k hk
  show relA (3*i+2) (cxA (3*(i-1)+2) (3*i+2)
    (cxA (3*i+2) (3*(i+1)) (cxA (3*i+2) (3*(i+1)+1) f))) k = f k
  rw [Frm_relA (B := B) (3*i+2) (by omega) _ k hk,
    Frm_cxA (B := B) (3*(i-1)+2) (3*i+2) (by omega) _ k hk,
    Frm_cxA (B := B) (3*i+2) (3*(i+1)) (by omega) _ k hk,
    Frm_cxA (B := B) (3*i+2) (3*(i+1)+1) (by omega) _ k hk]

theorem Cng_vMInt {B : Nat} (i : Nat) (h : 3*i+4 < B) : Cng B (vMInt i) := by
  intro f g hfg
  exact Cng_relA (3*i+2) _ _
    (Cng_cxA (3*(i-1)+2) (3*i+2) (by omega) (by omega) _ _
      (Cng_cxA (3*i+2) (3*(i+1)) (by omega) (by omega) _ _
        (Cng_cxA (3*i+2) (3*(i+1)+1) (by omega) (by omega) f g hfg)))

/-! ### §L2. The composites -/

theorem Frm_vFwd {B : Nat} (j : Nat) (h : 3*j+4 < B) : Frm B (vFwd j) := by
  induction j with
  | zero => exact Frm_vFirst (by omega)
  | succ m ih =>
      intro f k hk
      show vInt (m+1) (vFwd m f) k = f k
      rw [Frm_vInt (B := B) (m+1) (by omega) _ k hk, ih (by omega) f k hk]

theorem Cng_vFwd {B : Nat} (j : Nat) (h : 3*j+4 < B) : Cng B (vFwd j) := by
  induction j with
  | zero => exact Cng_vFirst (by omega)
  | succ m ih =>
      intro f g hfg
      exact Cng_vInt (m+1) (by omega) _ _ (ih (by omega) f g hfg)

theorem Frm_vCas {B : Nat} (n : Nat) (h : ∀ k, k < n → 3*k+1 < B) : Frm B (vCas n) := by
  induction n with
  | zero => intro f k _; rfl
  | succ m ih =>
      intro f k hk
      show cxA (3*m) (3*m+1) (vCas m f) k = f k
      rw [Frm_cxA (B := B) (3*m) (3*m+1) (h m (by omega)) _ k hk,
        ih (fun p hp => h p (by omega)) f k hk]

theorem Cng_vCas {B : Nat} (n : Nat) (h : ∀ k, k < n → 3*k+1 < B) : Cng B (vCas n) := by
  induction n with
  | zero => intro f g hfg k hk; exact hfg k hk
  | succ m ih =>
      intro f g hfg
      have hm := h m (Nat.lt_succ_self m)
      exact Cng_cxA (3*m) (3*m+1) (by omega) hm _ _
        (ih (fun p hp => h p (by omega)) f g hfg)

theorem Frm_vRevSeg {B : Nat} (j : Nat) (hj : 3*j+4 < B) (m : Nat) : Frm B (vRevSeg j m) := by
  induction m with
  | zero => intro f k _; rfl
  | succ p ih =>
      intro f k hk
      show vMInt (j - p) (vRevSeg j p f) k = f k
      rw [Frm_vMInt (B := B) (j - p) (by omega) _ k hk, ih f k hk]

theorem Cng_vRevSeg {B : Nat} (j : Nat) (hj : 3*j+4 < B) (m : Nat) : Cng B (vRevSeg j m) := by
  induction m with
  | zero => intro f g hfg k hk; exact hfg k hk
  | succ p ih =>
      intro f g hfg
      exact Cng_vMInt (j - p) (by omega) _ _ (ih f g hfg)

/-- **★★★★★ THE FOOTPRINT IS THE BAND.**  `vAll j` fixes every wire `≥ 3(j+2)` — this IS
`measAdder_S`'s frame clause, and nothing weaker would let the gadget be called from inside a
larger register. -/
theorem Frm_vAll (j : Nat) : Frm (3*(j+2)) (vAll j) := by
  intro f k hk
  show vMFirst (vRevSeg j j (vMLast (j+1) (vCas (j+2) (vLast (j+1) (vFwd j f))))) k = f k
  rw [Frm_vMFirst (B := 3*(j+2)) (by omega) _ k hk,
    Frm_vRevSeg (B := 3*(j+2)) j (by omega) j _ k hk,
    Frm_vMLast (B := 3*(j+2)) (j+1) (by omega) _ k hk,
    Frm_vCas (B := 3*(j+2)) (j+2) (fun p hp => by omega) _ k hk,
    Frm_vLast (B := 3*(j+2)) (j+1) (by omega) _ k hk,
    Frm_vFwd (B := 3*(j+2)) j (by omega) f k hk]

/-- **★★★★★ AND IT READS NOTHING OUTSIDE THE BAND EITHER.**  Two inputs agreeing below `3(j+2)`
have outputs agreeing below `3(j+2)`.  This is what carries the shipped `adder_input_F` chain to
the arbitrary `f` the spec quantifies over. -/
theorem Cng_vAll (j : Nat) : Cng (3*(j+2)) (vAll j) := by
  intro f g hfg
  exact Cng_vMFirst (by omega) _ _
    (Cng_vRevSeg j (by omega) j _ _
      (Cng_vMLast (j+1) (by omega) _ _
        (Cng_vCas (j+2) (fun p hp => by omega) _ _
          (Cng_vLast (j+1) (by omega) _ _ (Cng_vFwd j (by omega) f g hfg)))))

/-! ## §D. THE READ DECODER

The target decoder `gidney_target_val_eq_sum_when_bits_match` is shipped
(`UncomputeCascade/Correctness.lean:126`).  Its read-side mirror is not, so it is proved here at
the same generality (`R % 2^bits`, no bound on `R`). -/

theorem gidney_read_val_eq_when_bits_match (bits R : Nat) (f : Nat → Bool)
    (h : ∀ i, i < bits → f (read_idx i) = R.testBit i) :
    gidney_read_val bits f = R % 2^bits := by
  induction bits with
  | zero => simp [gidney_read_val, Nat.mod_one]
  | succ k ih =>
      have h_k : f (read_idx k) = R.testBit k := h k (by omega)
      have ih_inst : gidney_read_val k f = R % 2^k := ih (fun i hi => h i (by omega))
      unfold gidney_read_val
      rw [ih_inst, h_k, nat_mod_two_pow_succ_eq]

/-! ## §C. `measAdder_classical_S`, CLOSED -/

/-- The arbitrary `f` of the spec agrees with the canonical encoding across the whole band. -/
theorem encoding_agrees_on_band (j a b : Nat) (f : Nat → Bool)
    (hread : ∀ i, i < j+2 → f (3*i) = a.testBit i)
    (htgt : ∀ i, i < j+2 → f (3*i+1) = b.testBit i)
    (hcar : ∀ i, i < j+2 → f (3*i+2) = false) :
    ∀ k, k < 3*(j+2) → f k = adder_input_F (j+2) a b k := by
  intro k hk
  have hd : k / 3 < j + 2 := by omega
  have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have hkk : k = 3 * (k / 3) := by omega
    rw [hkk, hread _ hd]
    exact (adder_input_F_at_read_idx (j+2) a b (k/3) hd).symm
  · have hkk : k = 3 * (k / 3) + 1 := by omega
    rw [hkk, htgt _ hd]
    exact (adder_input_F_at_target_idx (j+2) a b (k/3) hd).symm
  · have hkk : k = 3 * (k / 3) + 2 := by omega
    rw [hkk, hcar _ hd]
    exact (adder_input_F_at_carry_idx (j+2) a b (k/3)).symm

/-- **★★★★★★ THE LAST OBLIGATION OF MeasAdder, DISCHARGED.** -/
theorem measAdder_classical_S_holds (j : Nat) : measAdder_classical_S j := by
  intro a b f ha hb hread htgt hcar
  set F : Nat → Bool := adder_input_F (j+2) a b with hF
  have hagree : ∀ k, k < 3*(j+2) → f k = F k := encoding_agrees_on_band j a b f hread htgt hcar
  -- the shipped chain, at the canonical input
  have hinv := Gidney.post_full_reverse_invariant_holds (j+2) a b (by omega) ha hb
  -- transport it to `vAll j f` at every read / target index of the band
  have hread' : ∀ i, i < j+2 → vAll j f (read_idx i) = a.testBit i := by
    intro i hi
    have hb1 : read_idx i < 3*(j+2) := by unfold read_idx; omega
    rw [Cng_vAll j f F hagree (read_idx i) hb1,
      vAll_eq_unitary_off_carry j F (read_idx i) (by intro m; unfold read_idx carry_idx; omega)]
    exact (hinv i hi).2
  have htgt' : ∀ i, i < j+2 → vAll j f (target_idx i) = (a+b).testBit i := by
    intro i hi
    have hb1 : target_idx i < 3*(j+2) := by unfold target_idx; omega
    rw [Cng_vAll j f F hagree (target_idx i) hb1,
      vAll_eq_unitary_off_carry j F (target_idx i) (by intro m; unfold target_idx carry_idx; omega)]
    exact (hinv i hi).1
  refine ⟨?_, ?_, ?_⟩
  · exact gidney_target_val_eq_sum_when_bits_match (j+2) (a+b) (vAll j f) htgt'
  · rw [gidney_read_val_eq_when_bits_match (j+2) a (vAll j f) hread']
    exact Nat.mod_eq_of_lt ha
  · intro k hk
    exact Frm_vAll j f k hk

/-! ## §R. THE RECORD SLOTS THAT FALL OUT

`hS` is now a theorem, not a hypothesis; `hNmoves` was already derived FROM `hS`
(`MeasAdderSpace` §N0), so it lands with it; and `A1` — the per-branch half of `measAdder_A` —
rides the same equation, because the shipped `gidneyMeasFullReverse_carry_clear` says every carry
comes back to `0` on the value column. -/

/-- **★★★★★★ `hS`, DISCHARGED — ON THE MIXTURE, NOT ON A PURE STATE.**  ∀ `dim`, ∀ `env` admitted
by `measAdder_W` (`2 ≤ n`, `3n ≤ dim`, **and** the two record-band clauses `3n ≤ cb`,
`cb + n ≤ dim`), ∀ lowering `C`, ∀ operands `a b` and ∀ encoding state `f`: the canonical path's
channel carries `|f⟩⟨f|` to `bandMix dim cb n g` — the uniform mixture over the record band with
ONE qubit content `g` — whose target register holds `(a+b) mod 2ⁿ`, whose read register still
holds `a`, and which agrees with `f` on every wire outside the band.

⚠⚠ **THIS DOCSTRING SAID "to a PURE basis state" UNTIL 2026-08-18, AND THAT WAS FALSE OF THE
SHIPPED PROGRAM.**  `MeasAdderState` §X3/§X4 compute the release cell's channel and prove no
`pureOf` equals it: the outcome is written to a real record slot now and nothing clears it.  ★ The
mixture form is STRICTLY STRONGER, not a retreat — it asserts the SAME `g` describes the qubits in
every one of the `2^n` measurement branches, where the pure form could only ever have spoken about
one.  `bandMix dim cb 0 = pureOf dim`, so the old reading is literally its `n = 0` instance. -/
theorem measAdder_hS_holds :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C :=
  measAdder_hS_of_classical measAdder_classical_S_holds

/-- **`hNmoves`, DISCHARGED** — as `MeasAdderSpace` §N0 already showed, it is an INSTANCE of `hS`
(`1 + 1` at every `W`-admitted width), so it costs nothing beyond the line above. -/
theorem measAdder_N_moves_holds : measAdder_N_moves :=
  measAdder_N_moves_of_S measAdder_hS_holds

/-- Every carry ancilla comes back to `0` on the value column — the shipped cascade clears them,
and `vAll` IS that cascade (§W2). -/
theorem vAll_clears_carries (j : Nat) (f : Nat → Bool) (i : Nat) (hi : i < j+2) :
    vAll j f (carry_idx i) = false := by
  rw [vAll_is_measured_reverse_of_the_invariant_state j f, measured_reverse_eq_applyNat]
  exact gidneyMeasFullReverse_carry_clear j _ i hi

/-- **★★★★★ `A1`, DISCHARGED** — the PER-BRANCH half of `measAdder_A`, verbatim as it appears in
the record's own definition.  The output density is `bandMix dim cb n g`: the `2^n` measurement
branches differ ONLY in the record slots and share the single qubit content `g`, whose every carry
is at `|0⟩`.

⚠⚠ **RE-PROVED 2026-08-18 ON THE MIXTURE FORM.**  It used to read `c_eval C (pureOf dim f) =
pureOf dim g` and be discharged by `measAdder_lowering_channel`, which `MeasAdderState` §X4
REFUTES for the shipped release: the outcome is recorded now, so the output is classical-quantum.
The new form is strictly stronger — it does not assume one branch carries all the weight, it says
the carry is clean in EVERY branch — and its proof is `measAdder_lowering_channel_mixture`, the
same `vAll` witness through a mixture-valued ledger.

⚠ This is `A1` ONLY.  `measAdder_A` is a CONJUNCTION, and its second conjunct `A2` — the
outcome-averaged channel clause, `∀ ρ`, with no precondition on `ρ` at all — is NOT proved here
and does NOT follow from `A1`: `A1` speaks only about basis inputs, and the record's own docstring
is explicit that the two readings are independent.  Stated separately rather than folded in, so
that no reader can mistake the half for the whole. -/
theorem measAdder_A1_holds (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (C : BaseCom dim) (hC : lowerProg dim env = some C) :
    ∀ (a b : Nat) (f : Nat → Bool), Encodes env a b f →
      ∃ g : Nat → Bool, c_eval C (pureOf dim f) = bandMix dim (cbOf env) (nOf env) g
        ∧ ∀ i, i < nOf env → g (carry_idx i) = false := by
  intro a b f henc
  obtain ⟨hn2, hband, hsep, hcont⟩ := hw
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by omega⟩
  refine ⟨vAll j f,
    measAdder_lowering_channel_mixture dim env j hj hband hsep hcont C hC f henc.2.2.2.2.2,
    fun i hi => ?_⟩
  exact vAll_clears_carries j f i (by omega)

/-- **★★★★★★ MeasAdder, NINE SLOTS FILLED.**  `hA` is the only hypothesis left — and only its `A2`
half is actually open (`measAdder_A1_holds` above).  Everything else in `GadgetSpec` is supplied by
a compiled theorem. -/
noncomputable def measAdderSpec_nineSlotsFilled
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env) :
    GadgetSpec :=
  measAdderSpec_sixSlotsFilled measAdder_hS_holds hA

/-- ★ …and it is about THIS circuit, at THIS environment and THIS fuel. -/
theorem measAdderSpec_nineSlotsFilled_prog
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env) :
    (measAdderSpec_nineSlotsFilled hA).prog = measAdder
      ∧ (measAdderSpec_nineSlotsFilled hA).genv = gidneyGadgets
      ∧ (measAdderSpec_nineSlotsFilled hA).fuel [] = 24 :=
  ⟨rfl, rfl, rfl⟩

/-! ## §V. THE VERIFIER GATE -/

#print axioms measured_reverse_eq_applyNat
#print axioms vAll_eq_unitary_off_carry
#print axioms Frm_vAll
#print axioms Cng_vAll
#print axioms measAdder_classical_S_holds
#verify_clean Exercise.Spec.MeasAdder.measured_reverse_eq_applyNat
#verify_clean Exercise.Spec.MeasAdder.vAll_eq_unitary_off_carry
#verify_clean Exercise.Spec.MeasAdder.Frm_vAll
#verify_clean Exercise.Spec.MeasAdder.Cng_vAll
#verify_clean Exercise.Spec.MeasAdder.gidney_read_val_eq_when_bits_match
#verify_clean Exercise.Spec.MeasAdder.measAdder_classical_S_holds
#print axioms measAdder_hS_holds
#print axioms measAdder_N_moves_holds
#verify_clean Exercise.Spec.MeasAdder.measAdder_hS_holds
#verify_clean Exercise.Spec.MeasAdder.measAdder_N_moves_holds
#verify_clean Exercise.Spec.MeasAdder.vAll_clears_carries
#verify_clean Exercise.Spec.MeasAdder.measAdder_A1_holds
#verify_clean Exercise.Spec.MeasAdder.measAdderSpec_nineSlotsFilled_prog

end Exercise.Spec.MeasAdder
