import FormalRV.QParamSpecPPM.CitedPacketDraft

/-! Packet-backed conditional assembly with the existing branch allocation discipline. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedPacketDraft

open FormalRV.Shor.Program.GateLang

/-- Retain both branch admissions and select the executed branch's full quantitative bounds. -/
def ite {ctx sf tf s0 r0 off a b ta tb} (guard : GPred)
    (x : Draft ctx sf tf s0 r0 off a ta)
    (y : Draft ctx sf tf ⟨x.after.next, s0.names⟩ ⟨x.records.base, r0.cmap⟩ off b tb) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off (.ite guard a b) (.ite guard ta tb) where
  after := ⟨y.after.next, []⟩
  records := ⟨y.records.base, r0.cmap⟩
  lo := x.lo
  hi := y.hi
  bounds env := if guard.eval env ctx.ae then x.bounds env else y.bounds env
  conditions env := x.conditions env ∧ y.conditions env ∧ x.hi env = y.lo env
  isExact := x.isExact && y.isExact
  error_zero h env := by
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    split
    · exact x.error_zero hx env
    · exact y.error_zero hy env
  produced env h := by
    obtain ⟨P1, S1, J1, px⟩ := x.produced env h.1
    obtain ⟨P2, S2, J2, py⟩ := y.produced env h.2.1
    rw [h.2.2] at px
    exact ⟨_, _, _, px.ite guard py⟩

#verify_clean ite

end FormalRV.QParamSpecPPM.CitedPacketDraft
