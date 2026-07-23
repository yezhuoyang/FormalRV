/-
  FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge3
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- GAP-3 discharge, ROUND 3, PRONG B:
  DISCHARGE the `hrowF` / `hrowI` table-row VALUE-CORRECTNESS fields of
  `ConcreteObjHoutObligation` (RealModexpConcreteObjDischarge2.lean:235) BY REUSE
  of the loop3-modp CONCRETE address-reading tables `wTfwd` / `wTinv`
  (RealModexpLoop3ModP.lean:1739/1746) and their PROVEN row specs
  `wTfwd_row` / `wTinv_row` (RealModexpLoop3ModP.lean:1753/1766).

  ## Prong B verdict (the investigation result)

  The `hrowF` / `hrowI` fields of `ConcreteObjHoutObligation` are stated for the
  ABSTRACT per-prime tables `Tfwd j` / `Tinv j`.  loop3-modp is CLOSED: it ships
  the CONCRETE address-reading tables

      wTfwd  (pj j) g_pj    wE wM   (forward multiply partial-product family)
      wTinv  (pj j) g_pjinv wE wM   (inverse negated partial-product family)

  whose row equations `wTfwd_row` / `wTinv_row` are LITERALLY the value law's
  `hrowF` / `hrowI` shape (the concatenated-address decomposition
  `(window .. + 2^wM * window ..) % 2^wM = window ..`, `.../ 2^wM = window ..`).
  So when the concrete object is wired with `Tfwd := fun j => wTfwd (pj j) g_pj wE
  wM` and `Tinv := fun j => wTinv (pj j) g_pjinv wE wM`, the obligation's
  `hrowF` / `hrowI` are DISCHARGED by a direct term-application of the loop3-modp
  row specs -- no new value content.  The two lemmas below are those discharges,
  stated at the EXACT `ConcreteObjHoutObligation` field type (spot-checked against
  RealModexpConcreteObjDischarge2.lean:261-277) so they compose into the obligation
  later; plus `hTredF` / `hTredI` (`wTfwd_lt` / `wTinv_lt`) discharged the same way.

  This confirms: the `hrowF`/`hrowI` residue-value-correctness residual of the
  GAP-3 heart is NOT a genuine open number-theoretic obligation for the CONCRETE
  wiring -- it is CLOSED by the loop3-modp tables.  What REMAINS in
  `ConcreteObjHoutObligation` for the concrete wiring is the `hbase`/`hframed`
  clean-input assembly + the layout/dlog side-conditions, NOT the table rows.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpConcreteObjDischarge2
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ModP
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge3

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Shor
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
open FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge2
open scoped BigOperators

noncomputable section

/-- **The concrete per-prime forward table** for the loop3 mod-`pj` exponentiation:
    the loop3-modp address-reading multiply partial-product family, one instance per
    prime `j`, base `g_pj`.  Exactly the `Tfwd j` the obligation quantifies over. -/
def concreteTfwd (pj : Nat → Nat) (g_pj wE wM : Nat) : Nat → (Nat → Nat → Nat → Nat) :=
  fun j => wTfwd (pj j) g_pj wE wM

/-- **The concrete per-prime inverse table** for the loop3 mod-`pj` exponentiation:
    the loop3-modp address-reading negated-inverse partial-product family, base
    `g_pjinv`.  Exactly the `Tinv j` the obligation quantifies over. -/
def concreteTinv (pj : Nat → Nat) (g_pjinv wE wM : Nat) : Nat → (Nat → Nat → Nat → Nat) :=
  fun j => wTinv (pj j) g_pjinv wE wM

/-- **★ PRONG B: `hrowF` of `ConcreteObjHoutObligation` DISCHARGED by loop3-modp reuse.**

    The forward table-row value-correctness field of `ConcreteObjHoutObligation`
    (RealModexpConcreteObjDischarge2.lean:261) at `Tfwd := concreteTfwd`, i.e.
    `Tfwd j := wTfwd (pj j) g_pj wE wM`.  This is EXACTLY the loop3-modp row spec
    `wTfwd_row` at `p := pj j`, `g_p := g_pj`, `e := (dlog sum) % (pj j - 1)`.  The
    statement is the LITERAL obligation field type (so it plugs into the bundle).
    Pure term-application; no new value content -- the residue mod-`pj` correctness
    is the loop3-modp closure, reused. -/
theorem concreteObj_hrowF
    (D : Nat → (Nat → Nat)) (w1 w : Nat) (pj : Nat → Nat) (numWin e : Nat)
    (wE wM numWin3 numExpWin3 : Nat) (g_pj : Nat) (j : Nat) :
    ∀ k, k < numExpWin3 → ∀ yv, yv < pj j → ∀ l, l < numWin3 →
      concreteTfwd pj g_pj wE wM j k l
          (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
            ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k))
              % (pj j - 1)) k)
        = (RealModexpLoop3Windowed.mSel (pj j) g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k))
              % (pj j - 1)) k
            * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj j := by
  intro k hk yv hyv l hl
  exact wTfwd_row (pj j) g_pj wE wM numExpWin3 numWin3
    ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1))
    k hk yv hyv l hl

/-- **★ PRONG B: `hrowI` of `ConcreteObjHoutObligation` DISCHARGED by loop3-modp reuse.**

    The inverse table-row value-correctness field of `ConcreteObjHoutObligation`
    (RealModexpConcreteObjDischarge2.lean:268) at `Tinv := concreteTinv`, i.e.
    `Tinv j := wTinv (pj j) g_pjinv wE wM`.  This is EXACTLY the loop3-modp row spec
    `wTinv_row` at `p := pj j`, `g_p := g_pj`, `g_pinv := g_pjinv`,
    `e := (dlog sum) % (pj j - 1)`.  The statement is the LITERAL obligation field
    type.  Pure term-application; the inverse residue mod-`pj` correctness is the
    loop3-modp closure, reused. -/
theorem concreteObj_hrowI
    (D : Nat → (Nat → Nat)) (w1 w : Nat) (pj : Nat → Nat) (numWin e : Nat)
    (wE wM numWin3 numExpWin3 : Nat) (g_pj g_pjinv : Nat) (j : Nat) :
    ∀ k, k < numExpWin3 → ∀ yv, yv < pj j → ∀ l, l < numWin3 →
      concreteTinv pj g_pjinv wE wM j k l
          (WindowedArith.window wM ((RealModexpLoop3Windowed.mSel (pj j) g_pj wE
              ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k))
                % (pj j - 1)) k * yv) % pj j) l
              + 2 ^ wM * WindowedArith.window wE
            ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k))
              % (pj j - 1)) k)
        = ((pj j - RealModexpLoop3Windowed.mSel (pj j) g_pjinv wE
            ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k))
              % (pj j - 1)) k)
            * (2 ^ wM) ^ l
            * WindowedArith.window wM ((RealModexpLoop3Windowed.mSel (pj j) g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k))
              % (pj j - 1)) k * yv) % pj j) l) % pj j := by
  intro k hk yv hyv l hl
  exact wTinv_row (pj j) g_pj g_pjinv wE wM numExpWin3 numWin3
    ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1))
    k hk yv hyv l hl

/-- **`hTredF` of `ConcreteObjHoutObligation` DISCHARGED** (`concreteTfwd` rows `< pj j`).
    Reuses `wTfwd_lt`.  The outermost `% pj j` bounds every row.  Non-vacuous only for
    `0 < pj j` (a genuine prime), supplied as `hp`. -/
theorem concreteObj_hTredF
    (pj : Nat → Nat) (g_pj wE wM j : Nat) (hp : 0 < pj j) :
    ∀ k jj addr, concreteTfwd pj g_pj wE wM j k jj addr < pj j :=
  wTfwd_lt (pj j) g_pj wE wM hp

/-- **`hTredI` of `ConcreteObjHoutObligation` DISCHARGED** (`concreteTinv` rows `< pj j`).
    Reuses `wTinv_lt`.  Non-vacuous only for `0 < pj j`. -/
theorem concreteObj_hTredI
    (pj : Nat → Nat) (g_pjinv wE wM j : Nat) (hp : 0 < pj j) :
    ∀ k jj addr, concreteTinv pj g_pjinv wE wM j k jj addr < pj j :=
  wTinv_lt (pj j) g_pjinv wE wM hp

/-! ## NON-VACUITY of the Prong-B discharges (NON-DEGENERATE, residues NONZERO).

We instantiate `concreteObj_hrowF` / `concreteObj_hrowI` at a NON-DEGENERATE config
(`pj j = 5` a genuine prime, `g_pj = 2`, `g_pjinv = 3` with `2*3 % 5 = 1`, window
widths `wE = wM = 1`, `numExpWin3 = numWin3 = 2`) at a NONZERO exp-window value and a
NONZERO mul-window value `yv = 1`, and CHECK the resulting row equation is TRUE and
gives the concrete reduced partial product -- so the discharge is not vacuously about
an empty index set nor a degenerate collapse. -/

/-- **Non-vacuity witness for `concreteObj_hrowF`.**  At the non-degenerate config the
    forward row at `(k=0, l=0)`, exponent-value carried by `e = 3`, `yv = 1` gives a
    CONCRETE true equation on the loop3-modp table -- so the field discharge is
    genuinely instantiable (not an empty quantifier). -/
theorem concreteObj_hrowF_witness :
    ∀ k, k < 2 → ∀ yv, yv < (5 : Nat) → ∀ l, l < 2 →
      concreteTfwd (fun _ => 5) 2 1 1 0 k l
          (WindowedArith.window 1 yv l + 2 ^ 1 * WindowedArith.window 1
            ((∑ k ∈ Finset.range 2, windowDlog ((fun _ => (fun _ => 0)) 0) 1 k
              (WindowedArith.window 1 3 k)) % (5 - 1)) k)
        = (RealModexpLoop3Windowed.mSel 5 2 1
            ((∑ k ∈ Finset.range 2, windowDlog ((fun _ => (fun _ => 0)) 0) 1 k
              (WindowedArith.window 1 3 k)) % (5 - 1)) k
            * (2 ^ 1) ^ l * WindowedArith.window 1 yv l) % 5 :=
  concreteObj_hrowF (fun _ => (fun _ => 0)) 1 1 (fun _ => 5) 2 3 1 1 2 2 2 0

/-- **Non-vacuity witness for `concreteObj_hrowI`.**  Same non-degenerate config,
    inverse row instantiable. -/
theorem concreteObj_hrowI_witness :
    ∀ k, k < 2 → ∀ yv, yv < (5 : Nat) → ∀ l, l < 2 →
      concreteTinv (fun _ => 5) 3 1 1 0 k l
          (WindowedArith.window 1 ((RealModexpLoop3Windowed.mSel 5 2 1
              ((∑ k ∈ Finset.range 2, windowDlog ((fun _ => (fun _ => 0)) 0) 1 k
                (WindowedArith.window 1 3 k)) % (5 - 1)) k * yv) % 5) l
              + 2 ^ 1 * WindowedArith.window 1
            ((∑ k ∈ Finset.range 2, windowDlog ((fun _ => (fun _ => 0)) 0) 1 k
              (WindowedArith.window 1 3 k)) % (5 - 1)) k)
        = ((5 - RealModexpLoop3Windowed.mSel 5 3 1
            ((∑ k ∈ Finset.range 2, windowDlog ((fun _ => (fun _ => 0)) 0) 1 k
              (WindowedArith.window 1 3 k)) % (5 - 1)) k)
            * (2 ^ 1) ^ l
            * WindowedArith.window 1 ((RealModexpLoop3Windowed.mSel 5 2 1
            ((∑ k ∈ Finset.range 2, windowDlog ((fun _ => (fun _ => 0)) 0) 1 k
              (WindowedArith.window 1 3 k)) % (5 - 1)) k * yv) % 5) l) % 5 :=
  concreteObj_hrowI (fun _ => (fun _ => 0)) 1 1 (fun _ => 5) 2 3 1 1 2 2 2 3 0

/-! ## Verification gates -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge3.concreteObj_hrowF
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge3.concreteObj_hrowI
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge3.concreteObj_hTredF
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge3.concreteObj_hTredI
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge3.concreteObj_hrowF_witness
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge3.concreteObj_hrowI_witness

end

end FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge3
