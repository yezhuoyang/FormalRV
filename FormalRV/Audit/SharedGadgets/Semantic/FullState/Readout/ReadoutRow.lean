import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.RunwayAdd
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.ExpMeasureRow

/-!
# Full-state basis row of `readout`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ReadoutRow` that read no
program: `roW`, `roA`, `ROGeomN`, `ROGeom`, `roA_le`, `roPN`, `roQN`, `ro_comOK` and 1 more. CainXu2026 and
GidneyEkera2021 use them. `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ReadoutRow` keeps the
rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `readout` under its full-state basis row

Per machine word `z` the gadget copies the active register into its records:
`|setReg(z, cb, w, 0)⟩ ↦ |setReg(z, cb, w, getReg(z, act, w))⟩`, `w = regWidth(bits, gSep,
pieceLen)`, `act = pBase + (numMults%2)·(wBase − pBase)`. The leaf's action is its own record
sweep (`roChan`). Its call exports the row and the command's well-formedness. -/

namespace GEFullStatePilot

open scoped ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisReadout (roChain roFold roFold_succ roFold_slot roChan)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geSlotWidthBody gePieceCountBody geCeilDivBody)
open GEWordContract
open Matrix

/-! ### The row -/

/-- the `P·(2L+1)` register CainXu2026's `readout` still reads -/
def roW (bits g L : Nat) : Nat := (bits + g - 1) / g * (2 * L + 1)

/-- the active register's base -/
def roA (pb wb nM : Nat) : Nat := pb + nM % 2 * (wb - pb)

/-- the sweep's geometry, at a register width `n` -/
structure ROGeomN (dim n pb wb cb : Nat) : Prop where
  pos : 0 < n
  pw : pb + n ≤ wb
  wc : wb + n ≤ cb
  fit : cb + n ≤ dim

/-- CainXu2026's geometry -/
abbrev ROGeom (dim bits g L pb wb nM cb : Nat) : Prop := ROGeomN dim (roW bits g L) pb wb cb

theorem roA_le {pb wb nM : Nat} (h : pb ≤ wb) : pb ≤ roA pb wb nM ∧ roA pb wb nM ≤ wb := by
  unfold roA
  rcases Nat.mod_two_eq_zero_or_one nM with h0 | h1
  · rw [h0]; omega
  · rw [h1]; omega

def roPN (cb w z : Nat) : Nat := setRegN z cb w 0
def roQN (ab cb w z : Nat) : Nat := setRegN z cb w (getRegN z ab w)

/-! ### The leaf's own sweep -/

theorem ro_comOKN {dim n pb wb nM cb : Nat} (G : ROGeomN dim n pb wb cb) :
    ComOK (roChain dim (roA pb wb nM) cb n) := by
  have ⟨_, hpw, hwc, hfit⟩ := G
  have hA := roA_le (nM := nM) (show pb ≤ wb by omega)
  exact FormalRV.QParamSpec.Hoare.roChain_comOK dim _ cb _ (by omega) hfit

theorem ro_comOK {dim bits g L pb wb nM cb : Nat} (G : ROGeom dim bits g L pb wb nM cb) :
    ComOK (roChain dim (roA pb wb nM) cb (roW bits g L)) := ro_comOKN G

/-- a wire the sweep never writes keeps its bit -/
theorem roFold_off (B cb : Nat) : ∀ (W : Nat) (f : Nat → Bool) (q : Nat),
    (∀ k, k < W → q ≠ cb + k) → roFold B cb W f q = f q := by
  intro W
  induction W with
  | zero => intro _ _ _; rfl
  | succ M ih =>
      intro f q hq
      rw [roFold_succ]
      show update (roFold B cb M f) (cb + M) _ q = _
      rw [update_neq _ _ _ _ (hq M (by omega)), ih f q (fun k hk ↦ hq k (by omega))]

/-- The leaf's word action, from its own sweep, at any register width. -/
theorem ro_actionN {dim n pb wb nM cb : Nat} (G : ROGeomN dim n pb wb cb) (z : Nat) :
    c_eval (roChain dim (roA pb wb nM) cb n)
        (word dim (roPN cb n z) * (word dim (roPN cb n z))ᴴ) =
      word dim (roQN (roA pb wb nM) cb n z) * (word dim (roQN (roA pb wb nM) cb n z))ᴴ := by
  have ⟨_, hpw, hwc, hfit⟩ := G
  have hA := roA_le (nM := nM) (show pb ≤ wb by omega)
  set ab := roA pb wb nM
  set p := roPN cb n z
  have hpb : ∀ q, p.testBit q = if cb ≤ q ∧ q < cb + n then false else z.testBit q := by
    intro q
    simp only [p, roPN, testBit_setRegN, Nat.zero_testBit]
  have h := roChan dim ab cb n (fun k hk ↦ by omega) hfit n le_rfl (Nat.testBit p)
    (fun i hi ↦ by rw [hpb, ite_eq_left (by omega)])
  change c_eval _ (FormalRV.QParamSpec.BasisRail.pureOf dim (Nat.testBit p)) = _
  rw [h]
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [f_to_vec_congr dim _
    (Nat.testBit (roQN ab cb n z))]
  intro q hq
  simp only [roQN]
  rw [testBit_setRegN]
  by_cases h1 : cb ≤ q ∧ q < cb + n
  · obtain ⟨i, rfl⟩ : ∃ i, q = cb + i := ⟨q - cb, by omega⟩
    rw [roFold_slot ab cb n (fun a b ha hb ↦ by omega) n le_rfl _ i (by omega), ite_eq_left h1,
      hpb, ite_eq_right (by omega), testBit_getRegN]
    simp [show i < n by omega]
  · rw [ite_eq_right h1, roFold_off ab cb n _ q (fun k hk ↦ by omega), hpb, ite_eq_right h1]

theorem ro_action {dim bits g L pb wb nM cb : Nat} (G : ROGeom dim bits g L pb wb nM cb)
    (z : Nat) :
    c_eval (roChain dim (roA pb wb nM) cb (roW bits g L))
        (word dim (roPN cb (roW bits g L) z) * (word dim (roPN cb (roW bits g L) z))ᴴ) =
      word dim (roQN (roA pb wb nM) cb (roW bits g L) z) *
        (word dim (roQN (roA pb wb nM) cb (roW bits g L) z))ᴴ := ro_actionN G z

end GEFullStatePilot
