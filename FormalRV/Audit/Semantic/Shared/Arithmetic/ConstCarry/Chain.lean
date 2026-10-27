import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Pair
import FormalRV.QParamSpec.Basis.Arithmetic.CarryAddBridge

/-!
# A constant carry chain: the forward sweep

A register `[zB, zB + nL)` plus an addend `A F` that the label fixes off the chain (a constant, or
a constant masked by a control bit), with Gidney's temporary-AND carries on `[cB, cB + nC)`.  The
addend is never written: its bit `i` is XORed into the carry below by a toggle (`CX(ctl, c)` or
`X(c)` when the constant's bit is set), so forward cell `i ≥ 1` is
`CX(c_{i-1}, z_i); toggle; CCX(c_{i-1}, z_i, c_i); toggle; CX(c_{i-1}, c_i)` (`fwdCell`).  On a label
whose carries are clear, the sweep's first `i` carries hold the ripple carries of `zWord + A`
(`carryAtB`, `cin`) and register bits `1 … i-1` their carry-ins XORed in (`fwdLab`); cell `i` takes
`fwdLab F i` to `fwdLab F (i + 1)` (`fwd_step`, Boolean algebra; `fwdCell_pair` on pairs).
Jacinto2026's semiclassical coset initialiser runs it twice: in its controlled constant adder and
in its comparator.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Shared.ConstCarry

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParamSpec.Hoare (embedU_CNOT_pair embedU_CCX_pair)
open FormalRV.QParamSpec.BasisCarryTree (carryAtB carryAtB_succ maj3B)
open FormalRV.QParamSpec.BasisRail (bitWord testBit_bitWord)

/-- an update read at its own index, the index equation a side condition (for `simp (disch :=
omega)`) -/
theorem update_at (f : Nat → Bool) (c i : Nat) (v : Bool) (h : i = c) : update f c v i = v := by
  subst h; exact update_eq f i v

section Chain

variable (zB cB nL nC : Nat) (A : (Nat → Bool) → Nat)

/-- the chain's wires: the register and the carries -/
def ChainW (w : Nat) : Prop := (zB ≤ w ∧ w < zB + nL) ∨ (cB ≤ w ∧ w < cB + nC)

/-- the register's word -/
abbrev zWord (F : Nat → Bool) : Nat := bitWord (fun j ↦ F (zB + j)) nL

/-- the carry into bit `l` of the register plus the addend -/
abbrev cin (F : Nat → Bool) (l : Nat) : Bool := carryAtB (A F) (zWord zB nL F) l

/-- the toggle's action: the carry below bit `i` flipped by the addend's bit `i` -/
def togA (i : Nat) (G : Nat → Bool) : Nat → Bool :=
  update G (cB + i - 1) (xor (G (cB + i - 1)) ((A G).testBit i))

/-- forward cell `i ≥ 1`'s action on a label -/
def fwdCellA (i : Nat) (G : Nat → Bool) : Nat → Bool :=
  let G1 := update G (zB + i) (xor (G (zB + i)) (G (cB + i - 1)))
  let G2 := togA cB A i G1
  let G3 := update G2 (cB + i) (xor (G2 (cB + i)) (G2 (cB + i - 1) && G2 (zB + i)))
  let G4 := togA cB A i G3
  update G4 (cB + i) (xor (G4 (cB + i)) (G4 (cB + i - 1)))

/-- ★ the forward chain after its first `i` carries -/
def fwdLab (F : Nat → Bool) (i : Nat) : Nat → Bool := fun w ↦
  if cB ≤ w ∧ w < cB + i then cin zB nL A F (w - cB + 1)
  else if zB + 1 ≤ w ∧ w < zB + i then xor (F w) (cin zB nL A F (w - zB))
  else F w

/-- the addend reads no chain wire -/
def Local : Prop :=
  ∀ F G : Nat → Bool, (∀ w, ¬ ChainW zB cB nL nC w → F w = G w) → A F = A G

variable {zB cB nL nC A}

theorem fwdLab_off {F : Nat → Bool} {i w : Nat} (hi : i ≤ nL) (hiC : i ≤ nC)
    (hw : ¬ ChainW zB cB nL nC w) : fwdLab zB cB nL A F i w = F w := by
  unfold fwdLab ChainW at *
  rw [if_neg (by omega), if_neg (by omega)]

/-- a write on a chain wire keeps a label's agreement with `F` off the chain -/
theorem off_update {F G : Nat → Bool} (hG : ∀ w, ¬ ChainW zB cB nL nC w → G w = F w) {u : Nat}
    (hu : ChainW zB cB nL nC u) (v : Bool) :
    ∀ w, ¬ ChainW zB cB nL nC w → update G u v w = F w :=
  fun w hw ↦ by rw [update_neq _ _ _ _ (fun (e : w = u) ↦ hw (e ▸ hu)), hG w hw]

/-- the majority, as the sweep computes it -/
theorem maj_sweep (a z c : Bool) : xor ((xor c a) && (xor z c)) c = maj3B c z a := by
  cases a <;> cases z <;> cases c <;> rfl

/-- ★ forward cell `i` adds carry `i` -/
theorem fwd_step (hA : Local zB cB nL nC A) (hsep : zB + nL ≤ cB ∨ cB + nC ≤ zB)
    {F : Nat → Bool} {i : Nat} (h1 : 1 ≤ i) (hiL : i < nL) (hiC : i < nC)
    (hF : F (cB + i) = false) :
    fwdCellA zB cB A i (fwdLab zB cB nL A F i) = fwdLab zB cB nL A F (i + 1) := by
  have hL : ∀ w, ¬ ChainW zB cB nL nC w → fwdLab zB cB nL A F i w = F w :=
    fun w hw ↦ fwdLab_off (by omega) (by omega) hw
  have cz : ChainW zB cB nL nC (zB + i) := Or.inl ⟨by omega, by omega⟩
  have cc : ChainW zB cB nL nC (cB + i - 1) := Or.inr ⟨by omega, by omega⟩
  have cc' : ChainW zB cB nL nC (cB + i) := Or.inr ⟨by omega, by omega⟩
  have hZ : (zWord zB nL F).testBit i = F (zB + i) := testBit_bitWord _ _ _ hiL
  have hc : cin zB nL A F (i + 1) = maj3B (cin zB nL A F i) (F (zB + i)) ((A F).testBit i) := by
    rw [cin, carryAtB_succ, hZ]
  -- the addend's reads, on the intermediate labels
  have e1 := off_update hL cz (xor (fwdLab zB cB nL A F i (zB + i))
    (fwdLab zB cB nL A F i (cB + i - 1)))
  have hA1 := hA _ _ (fun w hw ↦ (e1 w hw))
  unfold fwdCellA togA
  simp only []
  rw [hA1]
  set G1 := update (fwdLab zB cB nL A F i) (zB + i)
    (xor (fwdLab zB cB nL A F i (zB + i)) (fwdLab zB cB nL A F i (cB + i - 1))) with hG1
  have e2 := off_update e1 cc (xor (G1 (cB + i - 1)) ((A F).testBit i))
  have e3 := off_update e2 cc' (xor (update G1 (cB + i - 1) (xor (G1 (cB + i - 1))
    ((A F).testBit i)) (cB + i)) (update G1 (cB + i - 1) (xor (G1 (cB + i - 1))
      ((A F).testBit i)) (cB + i - 1) && update G1 (cB + i - 1) (xor (G1 (cB + i - 1))
        ((A F).testBit i)) (zB + i)))
  rw [hA _ _ (fun w hw ↦ e3 w hw)]
  funext w
  simp (disch := omega) only [update_at, update_neq, hG1]
  by_cases hw1 : w = zB + i
  · subst hw1
    simp (disch := omega) only [update_at, update_neq, fwdLab, if_pos, if_neg]
    rw [show cB + i - 1 - cB + 1 = i by omega, show zB + i - zB = i by omega]
  by_cases hw2 : w = cB + i - 1
  · subst hw2
    simp (disch := omega) only [update_at, update_neq, fwdLab, if_pos, if_neg]
    simp
  by_cases hw3 : w = cB + i
  · subst hw3
    simp (disch := omega) only [update_at, fwdLab, if_pos, if_neg]
    rw [show cB + i - 1 - cB + 1 = i by omega, show cB + i - cB + 1 = i + 1 by omega, hc, hF]
    cases cin zB nL A F i <;> cases (A F).testBit i <;> cases F (zB + i) <;> rfl
  · simp (disch := omega) only [update_neq]
    unfold fwdLab
    split_ifs <;> first | rfl | omega

end Chain

/-! ## The forward sweep as a command -/

section Sweep

variable {dim : Nat} (zB cB nL nC : Nat) (A : (Nat → Bool) → Nat) (T : Nat → BaseCom dim)

/-- ★ forward cell `i ≥ 1`: `CX(c_{i-1}, z_i); toggle; CCX(c_{i-1}, z_i, c_i); toggle;
CX(c_{i-1}, c_i)` -/
noncomputable def fwdCell (i : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (cB + i - 1) (zB + i)))
    (Com.useq (T i) (Com.useq (Com.embedU (BaseUCom.CCX (cB + i - 1) (zB + i) (cB + i)))
      (Com.useq (T i) (Com.embedU (BaseUCom.CNOT (cB + i - 1) (cB + i))))))

/-- the toggles of the carries below `nC` act by `togA` -/
def TogPair : Prop :=
  ∀ i, 1 ≤ i → i < nC → ∀ G G' : Nat → Bool,
    c_eval (T i) (outerOf dim G G') = outerOf dim (togA cB A i G) (togA cB A i G')

/-- the carries clear -/
def CarriesClear (F : Nat → Bool) : Prop := ∀ j, j < nC → F (cB + j) = false

variable {zB cB nL nC A T}

theorem fwdCell_pair (hT : TogPair cB nC A T) {i : Nat} (h1 : 1 ≤ i) (hiC : i < nC) (hz : zB + i < dim)
    (hc : cB + i < dim) (hne1 : cB + i - 1 ≠ zB + i) (hne2 : zB + i ≠ cB + i)
    (G G' : Nat → Bool) :
    c_eval (fwdCell zB cB T i) (outerOf dim G G') =
      outerOf dim (fwdCellA zB cB A i G) (fwdCellA zB cB A i G') := by
  simp only [fwdCell, c_eval_useq]
  rw [embedU_CNOT_pair dim _ _ (by omega) hz hne1, one_smul, hT i h1 hiC,
    embedU_CCX_pair dim _ _ _ (by omega) hz hc hne1 (by omega) hne2, hT i h1 hiC,
    embedU_CNOT_pair dim _ _ (by omega) hc (by omega), one_smul]
  rfl

/-- a forward cell does not see an `X` on a wire it does not touch -/
theorem XCov_fwdCell {i w : Nat} (h1 : 1 ≤ i) (hw : w < dim) (hz : zB + i < dim) (hc : cB + i < dim)
    (hne1 : cB + i - 1 ≠ zB + i) (hne2 : zB + i ≠ cB + i) (hTw : FormalRV.Examples.Lookup.SegCohGeneric.XCov dim w (T i))
    (hwz : w ≠ zB + i) (hwc : w ≠ cB + i) (hwc' : w ≠ cB + i - 1) :
    FormalRV.Examples.Lookup.SegCohGeneric.XCov dim w (fwdCell zB cB T i) :=
  FormalRV.Examples.Lookup.SegCohGeneric.XCov_useq dim w _ _
    (FormalRV.Examples.Lookup.SegCohGeneric.XCov_CNOT dim w _ _ hw (by omega) hz hne1 hwc' hwz)
    (FormalRV.Examples.Lookup.SegCohGeneric.XCov_useq dim w _ _ hTw
      (FormalRV.Examples.Lookup.SegCohGeneric.XCov_useq dim w _ _
        (FormalRV.Examples.Lookup.SegCohGeneric.XCov_CCX dim w _ _ _ hw (by omega) hz hc hne1
          (by omega) hne2 hwc' hwz hwc)
        (FormalRV.Examples.Lookup.SegCohGeneric.XCov_useq dim w _ _ hTw
          (FormalRV.Examples.Lookup.SegCohGeneric.XCov_CNOT dim w _ _ hw (by omega) hc (by omega) hwc'
            hwc))))

/-- a forward cell never touches a wire it does not name -/
theorem fwdCell_avoids {i w : Nat} (hTw : FormalRV.QParamSpec.Hoare.ComAvoids w (T i))
    (hwz : w ≠ zB + i) (hwc : w ≠ cB + i) (hwc' : w ≠ cB + i - 1) :
    FormalRV.QParamSpec.Hoare.ComAvoids w (fwdCell zB cB T i) :=
  .useq (FormalRV.QParamSpec.Hoare.ComAvoids_CNOT hwc' hwz) (.useq hTw
    (.useq (FormalRV.QParamSpec.Hoare.ComAvoids_CCX hwc' hwz hwc) (.useq hTw
      (FormalRV.QParamSpec.Hoare.ComAvoids_CNOT hwc' hwc))))

/-- ★★ **The forward sweep**: on labels whose carries are clear, its `n` cells after the first
carry leave the first `n + 1` carries -/
theorem fwd_sweep (hT : TogPair cB nC A T) (hA : Local zB cB nL nC A)
    (hsep : zB + nL ≤ cB ∨ cB + nC ≤ zB) (hdz : zB + nL ≤ dim) (hdc : cB + nC ≤ dim) (n : Nat)
    (hnL : n + 1 ≤ nL) (hnC : n + 1 ≤ nC) (F G : Nat → Bool) (hF : CarriesClear cB nC F)
    (hG : CarriesClear cB nC G) :
    c_eval (FormalRV.QParam.ExE.comAsc (fun k ↦ fwdCell zB cB T (1 + k)) n)
        (outerOf dim (fwdLab zB cB nL A F 1) (fwdLab zB cB nL A G 1)) =
      outerOf dim (fwdLab zB cB nL A F (1 + n)) (fwdLab zB cB nL A G (1 + n)) := by
  have h := FormalRV.QParamSpec.Hoare.MixAct.chain (dim := dim) (fun k ↦ fwdCell zB cB T (1 + k))
    (fun F ↦ CarriesClear cB nC F) (fun _ ↦ []) (fun k F ↦ fwdLab zB cB nL A F (1 + k)) n
    (fun k hk F G hF hG ↦ by
      rw [fwdCell_pair hT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        fwd_step hA hsep (by omega) (by omega) (by omega) (hF _ (by omega)),
        fwd_step hA hsep (by omega) (by omega) (by omega) (hG _ (by omega)),
        List.length_nil, pow_zero, one_smul, FormalRV.Examples.Lookup.SegCohGeneric.mix_nil,
        Nat.add_assoc])
    (fun k _ w hw ↦ by simp [FormalRV.QParamSpec.Hoare.loopRecs] at hw) n le_rfl F G hF hG
  have e : FormalRV.QParamSpec.Hoare.loopRecs (fun _ ↦ ([] : List Nat)) n = [] := by
    simp [FormalRV.QParamSpec.Hoare.loopRecs]
  rw [h, e, List.length_nil, pow_zero, one_smul, FormalRV.Examples.Lookup.SegCohGeneric.mix_nil]

end Sweep

#verify_clean fwd_step
#verify_clean fwd_sweep
#verify_clean fwdCell_avoids

end FormalRV.Audit.Shared.ConstCarry
