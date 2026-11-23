import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.AddAdmit

/-!
# The windows' integer event

`hp` bounds the masks' probability that some window of the model is inexact (`iqExact`).  This
module states that event over integers: the windows' integer trajectory (`iqPt`: the first
lookup's entry, then the reduced affine sum with each window's entry) and, at each point
addition, the point reduced with `x` not the entry's, the tables and masks as promised, and the
integer run exact and leaving no sign (`IqWinInt`, `IqIntEx`).

* **`iq_exact_of_int`**: on the integer event the windows are exact and leave the trajectory's
  point; **`iq_exact_of_intEx`**: on the event every window is exact (`iqExact`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Exact

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Compilation.Run
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.Symbolic (tableOf)
open FormalRV.Audit.IonQ.Compilation.Admission (IqAdm)
open FormalRV.Audit.IonQ.Driver (iqQ iqXw iqAnc iqCtl iqWid iqNA iqNE iqExact)
open FormalRV.Audit.IonQ.Success (Pair expWord)
open FormalRV.Audit.Shared.Semiclassical (blkPos trData trExact)

/-! ## The windows' integer trajectory -/

/-- **The point after the first `k` windows on the exponent word `E`, as integers**: the first
lookup's entry, then the reduced affine sum with each window's entry. -/
noncomputable def iqPt (aenv : ArrEnv) (v : String → Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | 1, E => (tableOf aenv "Tx" E, tableOf aenv "Ty" E)
  | m + 2, E => affSum (iqP v) (iqPt aenv v (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1))).1
      (iqPt aenv v (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1))).2
      (iqTx aenv v m (E / 2 ^ blkPos (iqWid v) (m + 1)))
      (iqTy aenv v m (E / 2 ^ blkPos (iqWid v) (m + 1)))

/-- **When window `m + 1`'s integer run is good** at the address `a` from the point `(x, y)`:
the point reduced with `x` not the entry's, the entries and masks as the tables promise, and the
run exact and leaving no sign. -/
def IqWinInt (aenv : ArrEnv) (v : String → Nat) (m a : Nat) (pt : Nat × Nat) : Prop :=
  pt.1 < iqP v ∧ pt.2 < iqP v ∧ (pt.1 : ZMod (iqP v)) ≠ iqTx aenv v m a ∧ IqTabs aenv v m a ∧
    IqAddInt aenv v m a pt.1 pt.2 ∧ IqAddSign aenv v m a pt.1 pt.2

/-- **The windows' integer event**: every point addition among the first `k` windows on `E` is
good on the integer trajectory. -/
def IqIntEx (aenv : ArrEnv) (v : String → Nat) : Nat → Nat → Prop
  | 0, _ => True
  | 1, _ => True
  | m + 2, E => IqIntEx aenv v (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1)) ∧
      IqWinInt aenv v m (E / 2 ^ blkPos (iqWid v) (m + 1))
        (iqPt aenv v (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1)))

set_option maxHeartbeats 4000000 in
/-- **Good integer windows are exact windows of the model**: on the integer event the first `k`
windows are exact and leave the integer trajectory's point. -/
theorem iq_exact_of_int (aenv : ArrEnv) (v : String → Nat) (dim : Nat) [Fact (iqP v).Prime]
    (A : IqAdm v) (P : IqPoint v) :
    ∀ k, k ≤ v "nWin" + 1 → ∀ E, E < 2 ^ blkPos (iqWid v) k → IqIntEx aenv v k E →
      trExact (iqWid v) (iqMdl aenv v dim).G (iqMdl aenv v dim).nx
        ((iqMdl aenv v dim).dat (2 ^ iqCtl v)) k E ∧
      (1 ≤ k → (iqPt aenv v k E).1 < iqP v → (iqPt aenv v k E).2 < iqP v →
        trData (iqWid v) (iqMdl aenv v dim).nx ((iqMdl aenv v dim).dat (2 ^ iqCtl v)) k E =
          ptData v (iqPt aenv v k E).1 (iqPt aenv v k E).2) := by
  have hp : iqP v ≤ 2 ^ v "nb" := Nat.sub_le _ _
  have h2 : 2 ^ v "nb" < 2 ^ (v "nb" + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc : 2 * (v "nb" + 1) ≤ iqCtl v := by simp only [iqCtl, iqXw]; omega
  intro k
  induction k with
  | zero => intro _ E _ _; exact ⟨trivial, fun h ↦ absurd h (by omega)⟩
  | succ k ih =>
    intro hkn E hE hex
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- the first window
      refine ⟨⟨trivial, trivial⟩, fun _ hx hy ↦ ?_⟩
      show firstNx aenv v (E / 2 ^ 0) (2 ^ iqCtl v % 2 ^ iqQ v) = _
      rw [pow_zero, Nat.div_one]
      exact firstNx_pt aenv v E (by simp only [iqPt] at hx; omega)
        (by simp only [iqPt] at hy; omega)
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hpos : blkPos (iqWid v) (m + 1 + 1) = blkPos (iqWid v) (m + 1) + v "wWin" := rfl
      obtain ⟨hex1, hW⟩ := hex
      obtain ⟨ih1, ih2⟩ := ih (by omega) (E % 2 ^ blkPos (iqWid v) (m + 1))
        (Nat.mod_lt _ (by positivity)) hex1
      generalize ha : E / 2 ^ blkPos (iqWid v) (m + 1) = a at hW
      have haw : a < 2 ^ v "wWin" := by
        rw [← ha, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm, ← hpos]
        exact hE
      obtain ⟨hx, hy, hne, hT, hok, hsg⟩ := hW
      have hd := ih2 (by omega) hx hy
      have hG := iq_admit aenv v dim m a _ _ A P hT haw hx hy hne hok hsg
      subst ha
      refine ⟨⟨ih1, ?_⟩, fun _ _ _ ↦ ?_⟩
      · rw [hd]; exact hG
      · obtain ⟨x', y', hx', hy', hd', -, hstep⟩ := hG.2
        have hxy := ptData_inj v (by omega) (by omega) (by omega) (by omega) hc hd'
        have e1 : trData (iqWid v) (iqMdl aenv v dim).nx ((iqMdl aenv v dim).dat (2 ^ iqCtl v))
            (m + 1 + 1) E = addNx aenv v m (E / 2 ^ blkPos (iqWid v) (m + 1))
              (trData (iqWid v) (iqMdl aenv v dim).nx ((iqMdl aenv v dim).dat (2 ^ iqCtl v))
                (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1))) := rfl
        have e2 : iqPt aenv v (m + 1 + 1) E = affSum (iqP v)
            (iqPt aenv v (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1))).1
            (iqPt aenv v (m + 1) (E % 2 ^ blkPos (iqWid v) (m + 1))).2
            (iqTx aenv v m (E / 2 ^ blkPos (iqWid v) (m + 1)))
            (iqTy aenv v m (E / 2 ^ blkPos (iqWid v) (m + 1))) := rfl
        rw [e1, e2, hd, hstep, ← hxy.1, ← hxy.2]

/-- **On the integer event every window is exact**: the event `hp` bounds holds whenever the
windows' integer event does. -/
theorem iq_exact_of_intEx (aenv : ArrEnv) (v : String → Nat) (dim : Nat) [Fact (iqP v).Prime]
    (A : IqAdm v) (P : IqPoint v) (e : Pair (iqNA v) (iqNE v - iqNA v))
    (hNA : iqNA v ≤ iqNE v)
    (h : IqIntEx aenv v (v "nWin" + 1) (expWord (iqNA v) (iqNE v - iqNA v) e)) :
    iqExact v (iqMdl aenv v dim) e := by
  have hlast : blkPos (iqWid v) (v "nWin" + 1) = iqNE v := FormalRV.Audit.IonQ.Driver.iqPos_last v
  have hE : expWord (iqNA v) (iqNE v - iqNA v) e < 2 ^ blkPos (iqWid v) (v "nWin" + 1) := by
    rw [hlast]
    exact lt_of_lt_of_eq (FormalRV.Audit.IonQ.Success.expWord_lt _ _ e) (by congr 1; omega)
  exact (iq_exact_of_int aenv v dim A P (v "nWin" + 1) le_rfl _ hE h).1

#verify_clean iq_exact_of_intEx

end FormalRV.Audit.IonQ.Compilation.Exact
