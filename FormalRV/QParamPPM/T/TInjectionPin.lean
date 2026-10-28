import FormalRV.QParamSpecPPM.Allocator.ContextualAllocation

/-!
# Exact symbolic allocation of the production T injection

This module pins the exact symbolic allocation of the production T injection. The pins expose the
existing `Circ` tree (`quarterCirc`, `injectionCirc`), including the conditional quarter gadget, the
negative sign's final quarter gadget, and every reset/measurement record (`record`, `quarterCursor`,
`injectionCursor`): `quarter_alloc` and `injection_alloc` give the allocation at arbitrary symbolic sites
and input cursor, and `positive_records` and `negative_records` the reserved record slots. They do not
assert a quantum channel theorem.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.TInjectionPin

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation

/-- Keep the allocator's exact association of successive symbolic increments. -/
def advance : Nat → GExpr → GExpr
  | 0, base => base
  | n + 1, base => .add (advance n base) (.lit 1)

def record (cfg : Placement) (base : GExpr) (n : Nat) : GExpr :=
  .add cfg.mBase (advance n base)

def quarterCursor (cfg : Placement) (st : Cursor) (m0 m1 : Nat) : Cursor :=
  ⟨advance 3 st.base,
    (.lit m1, record cfg st.base 2) :: (.lit m0, record cfg st.base 1) :: st.cmap⟩

/-- The actual source-language circuit emitted for one quarter gadget. Its frames are explicit. -/
def quarterCirc (cfg : Placement) (base site : GExpr) (axis : List PFactorS)
    (neg : Bool) : Circ :=
  let a := GExpr.add cfg.ancBase site
  let f := frameCirc cfg.ancBase cfg.dataOff axis
  let tail := Circ.cif (record cfg base 2) f
  .seq (.seq (Circ.mzInto a (record cfg base 0)) (.seq (.H a) (sGate a)))
    (.seq (measPCircAtWire cfg.ancBase cfg.dataOff cfg.measAnc
        (axis ++ [⟨site, .z, .anc⟩]) (record cfg base 1))
      (.seq (measPCircAtWire cfg.ancBase cfg.dataOff cfg.measAnc
          [⟨site, .x, .anc⟩] (record cfg base 2))
        (.seq (.cif (record cfg base 1) f) (if neg then .seq tail f else tail))))

/-- Local classical names must be distinct: otherwise the second write shadows the first.
The compiler uses the distinct pairs (0,1), (2,3), and (4,5). -/
theorem quarter_alloc (cfg : Placement) (st : Cursor) (site : GExpr) (m0 m1 : Nat)
    (hm : m0 ≠ m1) (r : RotSym) :
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff st.base st.cmap
      (quarterRot site m0 m1 r) =
      some (quarterCirc cfg st.base site r.axis r.neg,
        (quarterCursor cfg st m0 m1).base, (quarterCursor cfg st m0 m1).cmap) := by
  have hk : (GExpr.lit m1 == GExpr.lit m0) = false := by simp [hm.symm]
  cases hn : r.neg <;>
    simp [quarterRot, QParamPPMAST.seqAll, hn, allocCircAt, prepCirc,
      quarterCirc, quarterCursor, advance, record, hk]

def prefixCursor (cfg : Placement) (st : Cursor) : Cursor := quarterCursor cfg st 0 1

def injectionCursor (cfg : Placement) (st : Cursor) (neg : Bool) : Cursor :=
  let s := quarterCursor cfg (prefixCursor cfg st) 2 3
  if neg then quarterCursor cfg s 4 5 else s

/-- The T injection's circuit, with all operations in the emitted order. In particular,
the first outcome selects the positive quarter correction; the negative rotation adds its
unconditional negative quarter only after that correction and the second-outcome Pauli frame. -/
def injectionCirc (cfg : Placement) (st : Cursor) (a b c : GExpr) (r : RotSym) : Circ :=
  let aw := GExpr.add cfg.ancBase a
  let s3 := prefixCursor cfg st
  let q := quarterCirc cfg s3.base b r.axis false
  let correction := Circ.cif (record cfg st.base 1) q
  let s6 := quarterCursor cfg s3 2 3
  let tail := if r.neg then
      Circ.seq correction (quarterCirc cfg s6.base c r.axis true)
    else correction
  .seq (.seq (Circ.mzInto aw (record cfg st.base 0)) (.seq (.H aw) (tGate aw)))
    (.seq (measPCircAtWire cfg.ancBase cfg.dataOff cfg.measAnc
        (r.axis ++ [⟨a, .z, .anc⟩]) (record cfg st.base 1))
      (.seq (measPCircAtWire cfg.ancBase cfg.dataOff cfg.measAnc
          [⟨a, .x, .anc⟩] (record cfg st.base 2))
        (.seq (.cif (record cfg st.base 2) (frameCirc cfg.ancBase cfg.dataOff r.axis)) tail)))

/-- Exact production allocation at arbitrary symbolic sites and input cursor. No quantum
equality, successful whole-program interpretation, or synthesized channel is assumed. -/
theorem injection_alloc (cfg : Placement) (st : Cursor) (a b c : GExpr) (r : RotSym) :
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff st.base st.cmap
      (injectTRot a b c r) =
      some (injectionCirc cfg st a b c r,
        (injectionCursor cfg st r.neg).base, (injectionCursor cfg st r.neg).cmap) := by
  cases hn : r.neg <;>
    simp [injectTRot, QParamPPMAST.seqAll, hn, allocCircAt, prepCirc,
      quarterRot, injectionCirc, injectionCursor, prefixCursor, quarterCirc,
      quarterCursor, advance, record]

/-- Six slots are reserved even when the record-controlled correction does not run. -/
theorem positive_records (cfg : Placement) (st : Cursor) :
    (injectionCursor cfg st false).base = advance 6 st.base := rfl

/-- The negative rotation's final correction reserves three more distinct record slots. -/
theorem negative_records (cfg : Placement) (st : Cursor) :
    (injectionCursor cfg st true).base = advance 9 st.base := rfl

#verify_clean FormalRV.QParamPPM.TInjectionPin.quarter_alloc
#verify_clean FormalRV.QParamPPM.TInjectionPin.injection_alloc
#verify_clean FormalRV.QParamPPM.TInjectionPin.positive_records
#verify_clean FormalRV.QParamPPM.TInjectionPin.negative_records

end FormalRV.QParamPPM.TInjectionPin
