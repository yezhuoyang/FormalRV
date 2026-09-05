import FormalRV.Examples.Lookup.Proof
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings

/-!
# Shared GE and Lookup QROM circuit

The two bodies use different subtraction ASTs but elaborate identically once recursive
arguments are literalized. `SegCohTransport.geSegBody_elab_eq_lkSegBody` proves this at
arbitrary depth. The source contracts now differ: GE describes an actual segmented region
through `segWord`, while Lookup's existing prepared row is restricted to a straight target
map. Circuit identity remains useful; it does not establish equality of those contracts.
The general channel theorem `Examples.Lookup.SegCohNonConst.segChan_run_gen` remains the
semantic backbone for a future direct segmented assertion bridge.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §1 THE TWO FILES EMIT THE SAME CIRCUIT

⚠ Pinned at CONCRETE arguments, and that is the honest scope: `elabAt` literalises a call's
arguments, so the two spellings `addrBase+(d-1)` and `addrBase + d - 1` collapse to the same `Nat`
only once the arguments are concrete.  ⚠ THIS PARAGRAPH USED TO END "a generic statement needs an
induction on `d` ... worth doing, and NOT done here"; that is no longer true, see the ★★ below.

★ The table is NON-CONSTANT on purpose: a constant table would make the two leaf loops emit the
same `CX` set for every address and the pin would not distinguish the read from a no-op.

★★ SUPERSEDED FOR THE GENERIC CASE: `Semantic/SegCohTransport.lean` §4-§5 proves the same equality
at a SYMBOLIC `d`.  These two concrete pins are kept as the cheap regression on the parse. -/

/-- a table that differs between the two `d = 1` sub-reads. -/
def shTbl : List (String × (Nat → Nat)) :=
  [("T", fun k => if k = 5 then 3 else if k = 6 then 5 else 1)]

/-- ★★★★★★ **BYTE FOR BYTE, AT `d = 1`.** -/
theorem segCoh_elab_agrees_at_d1 :
    elabAt FormalRV.Examples.Lookup.lkGadgets shTbl 40 []
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit 1, GExpr.lit 3, GExpr.lit 0, GExpr.lit 4, GExpr.lit 20, GExpr.lit 1,
           GExpr.lit 2, GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 0, GExpr.lit 40]
          (MapExpr.gen (GExpr.var "#i")))
      = elabAt geGadgets shTbl 40 []
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit 1, GExpr.lit 3, GExpr.lit 0, GExpr.lit 4, GExpr.lit 20, GExpr.lit 1,
           GExpr.lit 2, GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 0, GExpr.lit 40]
          (MapExpr.gen (GExpr.var "#i"))) := rfl

/-- ★★★★★★ **AND AT `d = 2`**, where the recursion really branches — two sub-reads at bases
`base + 2^(d-1)` and `base`, a measurement, and a `when`. -/
theorem segCoh_elab_agrees_at_d2 :
    elabAt FormalRV.Examples.Lookup.lkGadgets shTbl 40 []
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit 2, GExpr.lit 3, GExpr.lit 0, GExpr.lit 4, GExpr.lit 20, GExpr.lit 1,
           GExpr.lit 2, GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 0, GExpr.lit 40]
          (MapExpr.gen (GExpr.var "#i")))
      = elabAt geGadgets shTbl 40 []
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit 2, GExpr.lit 3, GExpr.lit 0, GExpr.lit 4, GExpr.lit 20, GExpr.lit 1,
           GExpr.lit 2, GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 0, GExpr.lit 40]
          (MapExpr.gen (GExpr.var "#i"))) := rfl

/-- ⚠⚠ ANTI-VACUITY: the pinned circuit is NOT `Circ.skip`, so §1 compares something. -/
theorem segCoh_elab_is_not_trivial :
    elabAt geGadgets shTbl 40 []
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit 1, GExpr.lit 3, GExpr.lit 0, GExpr.lit 4, GExpr.lit 20, GExpr.lit 1,
           GExpr.lit 2, GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 0, GExpr.lit 40]
          (MapExpr.gen (GExpr.var "#i")))
      ≠ Circ.skip := by
  intro h
  exact Circ.noConfusion h

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
