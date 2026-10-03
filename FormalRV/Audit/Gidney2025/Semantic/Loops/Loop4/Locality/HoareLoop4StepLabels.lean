import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepSupport
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Coherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareCompareCoherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddCoherent

/-! # The fourth loop's step on a label family — the labels (2026-09-16)

The eight errors in the earlier draft are repaired. The pointwise development includes the
second lookup/readout, the two power products and their releases. `g15_eq` restores the entire
label after the products are released. The coherent source-row wrapper now imports this
helper into `FormalRV.Audit.Hoare`; this module alone is not a completed source row.

`gLoop4Step`'s lowered body (`HoareLoop4StepLowering.command`) on ONE basis label of the row's
shape, statement by statement: the trip's values (§1), the input label (§2), the stage labels as
compositions of the callees' basis actions (§3) and the pointwise facts each channel theorem
needs of them (§4).  The channel itself is `HoareLoop4StepChannel`; the row is above it.

The readouts' outcomes are parameters of the labels: `m1` (the first X-readout, `f+1` bits),
`m` (the flag), `m2` (the second X-readout, on the `m = 1` branch).  See
`DesignReview_2026_09_04/GidneyLoop4StepCoherent_2026_09_16.md`. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCoherent

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisMeasChain (Frames_fixes)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_at bandOverW_off)
open FormalRV.Audit.Gidney2025.LookupPP (ppAct relAct lookupPPAct ppAct_bands relAct_clears_pp
  FixesOn_ppAct FixesOn_relAct lookupPPAct_bands Frames_ppAct)
open FormalRV.Audit.Gidney2025.TableLoop (tbl_outer_fold)
open FormalRV.Audit.Gidney2025.AnfFold (anfFoldN)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto Frames_relAct ppAct_off relAct_off
  ppOut)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open HoareXReadoutInstrument (branch phase branch_record branch_off branch_data)
open HoareConstAddCoherent (labIn labOut labIn_of_facts labOut_flag labOut_rail0 labOut_rail1
  labOut_rail2)
open HoarePrepCallCells (amount)
open HoareLoop4StepLowering (half rest fixSlot flag twoLk cmpBase mx2Base relBase)
open HoareLoop4AdderReadout (recordBase nextBase next_base_value)
open HoareLoop4LookupPrefix (tailBase tail_base_value)
open HoareLoop4StepCells (Layout geo lk relW relWH)
open HoareLoop4Admission (stepSize)
open HoareLoop4Window (window window_bit)

/-! ## §1 THE TRIP'S VALUES -/

section Values
variable (v : String → Nat) (tanf : Nat → Nat) (acc res : Nat)

/-- the address word this trip copies out of the residue -/
def addr : Nat := window v res

/-- the first lookup's word: the ANF fold of cube `tOff` at the address -/
def t1 : Nat := anfFoldN tanf (v "w4") (v "f" + 1) (v "tOff") (addr v res) (2 ^ v "w4")

/-- the accumulator after the no-carry subtraction -/
def bsum : Nat := (acc + t1 v tanf res) % 2 ^ (v "f" + 1)

/-- the sign bit the add-back reads -/
def wrapB : Bool := (bsum v tanf acc res).testBit (v "f")

def wrapN : Nat := if wrapB v tanf acc res then 1 else 0

/-- the corrected accumulator -/
def accOut : Nat :=
  (bsum v tanf acc res + wrapN v tanf acc res * v "trunc") % 2 ^ (v "f" + 1)

/-- the comparison lookup's word: the ANF fold of cube `tOff + 2^w4` -/
def t2 : Nat :=
  anfFoldN tanf (v "w4") (v "f" + 1) (v "tOff" + 2 ^ v "w4") (addr v res) (2 ^ v "w4")

theorem addr_lt : addr v res < 2 ^ v "w4" := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem bsum_lt : bsum v tanf acc res < 2 ^ (v "f" + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem accOut_lt : accOut v tanf acc res < 2 ^ (v "f" + 1) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem wrapN_lt : wrapN v tanf acc res < 2 := by unfold wrapN; split <;> omega

theorem wrapN_testBit : (wrapN v tanf acc res).testBit 0 = wrapB v tanf acc res := by
  unfold wrapN; split <;> simp_all

theorem accOut_eq_result :
    accOut v tanf acc res =
      HoareModAddBackChain.result (v "f") (v "trunc") (bsum v tanf acc res) := by
  unfold accOut HoareModAddBackChain.result HoareModAddBackChain.wrap wrapN wrapB
  rfl

theorem anfFoldN_lt (tb : Nat → Nat) (a W tOff ad : Nat) :
    ∀ A, anfFoldN tb a W tOff ad A < 2 ^ W
  | 0 => by simp [anfFoldN]
  | A + 1 => by simp only [anfFoldN]; exact xorNN_lt _ _ _

theorem t1_lt : t1 v tanf res < 2 ^ (v "f" + 1) := anfFoldN_lt _ _ _ _ _ _
theorem t2_lt : t2 v tanf res < 2 ^ (v "f" + 1) := anfFoldN_lt _ _ _ _ _ _

end Values

/-! ## §2 THE INPUT LABEL -/

section Label
variable (v : String → Nat) (sp : Nat → Bool) (acc res : Nat)

/-- rail `r` of a three-rail register at `base` with `n` cells: wire `base + r + 3*k` -/
def onRail (base r n q : Nat) : Prop :=
  base + r ≤ q ∧ q < base + r + 3 * n ∧ (q - (base + r)) % 3 = 0

instance (base r n q : Nat) : Decidable (onRail base r n q) := by
  unfold onRail; infer_instance

/-- the cell index of a wire on a rail -/
def railIdx (base r q : Nat) : Nat := (q - (base + r)) / 3

/-- the row's input label: the register word `sp` with the row's bands written over it -/
def lab0 (q : Nat) : Bool :=
  if onRail (v "accBase") 0 (v "f" + 1) q then false
  else if onRail (v "accBase") 1 (v "f" + 1) q then acc.testBit (railIdx (v "accBase") 1 q)
  else if onRail (v "accBase") 2 (v "f" + 2) q then false
  else if onRail (v "resBase") 1 (v "W4" * v "w4") q then
    res.testBit (railIdx (v "resBase") 1 q)
  else if v "addrBase" ≤ q ∧ q < v "addrBase" + v "w4" then false
  else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w4" then false
  else if v "cb" ≤ q ∧ q < v "cb" + stepSize v then false
  else sp q

theorem onRail_at (base r n k : Nat) (hk : k < n) : onRail base r n (base + r + 3 * k) := by
  unfold onRail; omega

theorem railIdx_at (base r k : Nat) : railIdx base r (base + r + 3 * k) = k := by
  unfold railIdx; omega

theorem onRail_not (base r n q : Nat) (h : ¬ onRail base r n q) :
    ∀ k, k < n → q ≠ base + r + 3 * k := by
  intro k hk he
  exact h (he ▸ onRail_at base r n k hk)

/-- the layout's separations, restated where `omega` reads them -/
theorem seps (h : Layout v) :
    v "accBase" + 3 * (v "f" + 2) ≤ v "resBase" ∧
    v "resBase" + 3 * (v "ell" + 2) ≤ v "addrBase" ∧
    v "resBase" + 3 * (v "W4" * v "w4") ≤ v "addrBase" ∧ v "addrBase" + v "w4" ≤ v "ppBase" ∧
    v "ppBase" + 2 ^ v "w4" ≤ v "top" ∧ v "top" ≤ v "cb" ∧ v "cb" + stepSize v ≤ v "dim" ∧
    v "w4" < 2 ^ v "w4" :=
  ⟨h.acc_res, h.res_addr, h.res_pad, h.addr_pp, h.pp_top, h.top_cb, h.band_dim, h.pow⟩

theorem lab0_rail0 (k : Nat) (hk : k < v "f" + 1) :
    lab0 v sp acc res (v "accBase" + 3 * k) = false := by
  unfold lab0
  rw [if_pos (by simpa using onRail_at (v "accBase") 0 (v "f" + 1) k hk)]

theorem lab0_rail1 (k : Nat) (hk : k < v "f" + 1) :
    lab0 v sp acc res (v "accBase" + (3 * k + 1)) = acc.testBit k := by
  unfold lab0
  have h1 : onRail (v "accBase") 1 (v "f" + 1) (v "accBase" + (3 * k + 1)) := by
    unfold onRail; omega
  have h0 : ¬ onRail (v "accBase") 0 (v "f" + 1) (v "accBase" + (3 * k + 1)) := by
    unfold onRail; omega
  rw [if_neg h0, if_pos h1, show railIdx (v "accBase") 1 (v "accBase" + (3 * k + 1)) = k by
    unfold railIdx; omega]

theorem lab0_rail2 (k : Nat) (hk : k < v "f" + 2) :
    lab0 v sp acc res (v "accBase" + (3 * k + 2)) = false := by
  unfold lab0
  have h0 : ¬ onRail (v "accBase") 0 (v "f" + 1) (v "accBase" + (3 * k + 2)) := by
    unfold onRail; omega
  have h1 : ¬ onRail (v "accBase") 1 (v "f" + 1) (v "accBase" + (3 * k + 2)) := by
    unfold onRail; omega
  have h2 : onRail (v "accBase") 2 (v "f" + 2) (v "accBase" + (3 * k + 2)) := by
    unfold onRail; omega
  rw [if_neg h0, if_neg h1, if_pos h2]

theorem flag_eq : flag v = v "accBase" + (3 * (v "f" + 1) + 2) := by
  simp only [flag, ModAddBackRow.flagW]

theorem flagW_eq : ModAddBackRow.flagW (v "f") = 3 * (v "f" + 1) + 2 := rfl

theorem lab0_flag : lab0 v sp acc res (flag v) = false := by
  rw [flag_eq]
  exact lab0_rail2 v sp acc res (v "f" + 1) (by omega)

theorem lab0_res (h : Layout v) (k : Nat) (hk : k < v "W4" * v "w4") :
    lab0 v sp acc res (v "resBase" + 1 + 3 * k) = res.testBit k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  unfold lab0
  have h0 : ¬ onRail (v "accBase") 0 (v "f" + 1) (v "resBase" + 1 + 3 * k) := by
    unfold onRail; omega
  have h1 : ¬ onRail (v "accBase") 1 (v "f" + 1) (v "resBase" + 1 + 3 * k) := by
    unfold onRail; omega
  have h2 : ¬ onRail (v "accBase") 2 (v "f" + 2) (v "resBase" + 1 + 3 * k) := by
    unfold onRail; omega
  rw [if_neg h0, if_neg h1, if_neg h2, if_pos (onRail_at (v "resBase") 1 _ k hk), railIdx_at]

theorem lab0_addr (h : Layout v) (i : Nat) (hi : i < v "w4") :
    lab0 v sp acc res (v "addrBase" + i) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  unfold lab0
  have h0 : ¬ onRail (v "accBase") 0 (v "f" + 1) (v "addrBase" + i) := by unfold onRail; omega
  have h1 : ¬ onRail (v "accBase") 1 (v "f" + 1) (v "addrBase" + i) := by unfold onRail; omega
  have h2 : ¬ onRail (v "accBase") 2 (v "f" + 2) (v "addrBase" + i) := by unfold onRail; omega
  have h3 : ¬ onRail (v "resBase") 1 (v "W4" * v "w4") (v "addrBase" + i) := by
    unfold onRail; omega
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos ⟨by omega, by omega⟩]

theorem lab0_pp (h : Layout v) (s : Nat) (hs : s < 2 ^ v "w4") :
    lab0 v sp acc res (v "ppBase" + s) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  unfold lab0
  have h0 : ¬ onRail (v "accBase") 0 (v "f" + 1) (v "ppBase" + s) := by unfold onRail; omega
  have h1 : ¬ onRail (v "accBase") 1 (v "f" + 1) (v "ppBase" + s) := by unfold onRail; omega
  have h2 : ¬ onRail (v "accBase") 2 (v "f" + 2) (v "ppBase" + s) := by unfold onRail; omega
  have h3 : ¬ onRail (v "resBase") 1 (v "W4" * v "w4") (v "ppBase" + s) := by
    unfold onRail; omega
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg (by omega), if_pos ⟨by omega, by omega⟩]

theorem lab0_rec (h : Layout v) (q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + stepSize v) :
    lab0 v sp acc res q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  unfold lab0
  have h0 : ¬ onRail (v "accBase") 0 (v "f" + 1) q := by unfold onRail; omega
  have h1 : ¬ onRail (v "accBase") 1 (v "f" + 1) q := by unfold onRail; omega
  have h2 : ¬ onRail (v "accBase") 2 (v "f" + 2) q := by unfold onRail; omega
  have h3 : ¬ onRail (v "resBase") 1 (v "W4" * v "w4") q := by unfold onRail; omega
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg (by omega), if_neg (by omega), if_pos hq]

/-- a wire no band names -/
def Outside (q : Nat) : Prop :=
  ¬ onRail (v "accBase") 0 (v "f" + 1) q ∧ ¬ onRail (v "accBase") 1 (v "f" + 1) q ∧
  ¬ onRail (v "accBase") 2 (v "f" + 2) q ∧ ¬ onRail (v "resBase") 1 (v "W4" * v "w4") q ∧
  ¬ (v "addrBase" ≤ q ∧ q < v "addrBase" + v "w4") ∧
  ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w4") ∧
  ¬ (v "cb" ≤ q ∧ q < v "cb" + stepSize v)

theorem lab0_out (q : Nat) (hq : Outside v q) : lab0 v sp acc res q = sp q := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hq
  unfold lab0
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]

end Label

/-! ## §3 THE STAGE LABELS -/

section Stages
variable (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool) (acc res : Nat)

/-- the control band of the copy: rail 1 of the residue, from cell `j*w4` -/
def copyBase : Nat := v "resBase" + 3 * (v "j" * v "w4") + 1

/-- the first readout's record base -/
def mx1Base : Nat := recordBase v + v "f"

/-- after the copy: the window word on the address band -/
noncomputable def g1 : Nat → Bool :=
  cascActS (copyBase v) 3 (v "addrBase") 1 (v "w4") (lab0 v sp acc res)

/-- after the first lookup: the word `t1` on rail 0, the products released -/
noncomputable def g2 : Nat → Bool :=
  lookupPPAct (v "w4") (v "f" + 1) (v "addrBase") (v "ppBase") (v "accBase") 3 (v "tOff") tanf
    (g1 v sp acc res)

/-- after the subtraction: `bsum` on rail 1 -/
noncomputable def g3 : Nat → Bool := addAct (v "accBase") (v "f" - 1) (g2 v tanf sp acc res)

/-- after the first readout, outcome `m1`: rail 0 clear, the record band holding `m1` -/
noncomputable def g4 (m1 : Nat) : Nat → Bool :=
  branch (v "accBase") 3 (mx1Base v) (v "f" + 1) m1 (g3 v tanf sp acc res)

/-- after the sign copy: the flag holds `wrap` -/
noncomputable def g5 (m1 : Nat) : Nat → Bool :=
  update (g4 v tanf sp acc res m1) (flag v)
    (xor (g4 v tanf sp acc res m1 (flag v))
      (g4 v tanf sp acc res m1 (v "accBase" + (3 * v "f" + 1))))

/-- after the conditional add-back: `accOut` on rail 1 (the conditional adder's own label
shape) -/
noncomputable def g6 (m1 : Nat) : Nat → Bool :=
  labOut true (v "accBase") (v "f" + 1) (nextBase v) (ModAddBackRow.flagW (v "f")) (v "trunc")
    (bitWord (g5 v tanf sp acc res m1) (v "dim")) (wrapN v tanf acc res) (bsum v tanf acc res)

/-- after the flag readout, outcome `m`: the flag clear, the fixup slot holding `m` -/
noncomputable def g7 (m1 m : Nat) : Nat → Bool :=
  branch (flag v) 1 (fixSlot v) 1 m (g6 v tanf sp acc res m1)

/-- on the `m = 1` branch, after the second lookup: `t2` on rail 0 -/
noncomputable def g8 (m1 : Nat) : Nat → Bool :=
  lookupPPAct (v "w4") (v "f" + 1) (v "addrBase") (v "ppBase") (v "accBase") 3
    (v "tOff" + 2 ^ v "w4") tanf (g7 v tanf sp acc res m1 1)

/-- … and after the second readout, outcome `m2`: rail 0 clear, its record band holding `m2` -/
noncomputable def g10 (m1 m2 : Nat) : Nat → Bool :=
  branch (v "accBase") 3 (mx2Base v) (v "f" + 1) m2 (g8 v tanf sp acc res m1)

/-- after the conditional, on either branch -/
noncomputable def g11 (m1 m m2 : Nat) : Nat → Bool :=
  if m = 0 then g7 v tanf sp acc res m1 0 else g10 v tanf sp acc res m1 m2

noncomputable def g12 (m1 m m2 : Nat) : Nat → Bool :=
  ppAct (half v) (v "addrBase") (v "ppBase") (g11 v tanf sp acc res m1 m m2)

noncomputable def g13 (m1 m m2 : Nat) : Nat → Bool :=
  ppAct (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
    (g12 v tanf sp acc res m1 m m2)

noncomputable def g14 (m1 m m2 : Nat) : Nat → Bool :=
  relAct (half v) (v "addrBase") (v "ppBase") (g13 v tanf sp acc res m1 m m2)

noncomputable def g15 (m1 m m2 : Nat) : Nat → Bool :=
  relAct (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
    (g14 v tanf sp acc res m1 m m2)

/-- after the uncopy: the address band clear again -/
noncomputable def g16 (m1 m m2 : Nat) : Nat → Bool :=
  cascActS (copyBase v) 3 (v "addrBase") 1 (v "w4") (g15 v tanf sp acc res m1 m m2)

end Stages

/-! ## §4 THE STAGES, POINTWISE -/

section Pointwise
variable (v : String → Nat) (tanf : Nat → Nat) (sp : Nat → Bool) (acc res : Nat)

/-- the record bands, in order -/
theorem bands (h : Layout v) :
    recordBase v = v "cb" + lk v ∧ mx1Base v = recordBase v + v "f" ∧
    nextBase v = mx1Base v + (v "f" + 1) ∧ fixSlot v = nextBase v + v "f" ∧
    tailBase v = fixSlot v + 1 ∧ cmpBase v = tailBase v + lk v ∧
    mx2Base v = cmpBase v + (v "f" + 1) ∧ relBase v = mx2Base v + (v "f" + 1) ∧
    v "cb" + stepSize v = relBase v + relW v + relWH v := by
  have hpw := h.pow; have hsz := h.size
  refine ⟨?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold recordBase lk; omega
  · unfold nextBase mx1Base; rfl
  · unfold tailBase fixSlot; omega
  · unfold cmpBase twoLk tailBase nextBase recordBase lk; omega
  · unfold mx2Base cmpBase; omega
  · unfold relBase mx2Base; omega
  · unfold relBase twoLk lk at *; omega

/-! ### the copy -/

theorem copy_sep (h : Layout v) :
    ∀ i k, i < v "w4" → k < v "w4" → copyBase v + 3 * i ≠ v "addrBase" + 1 * k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hjw : (v "j" + 1) * v "w4" ≤ v "W4" * v "w4" := Nat.mul_le_mul_right _ h.j_lt
  intro i k hi hk
  unfold copyBase
  rw [Nat.add_mul, Nat.one_mul] at hjw
  omega

theorem copy_control (k : Nat) :
    copyBase v + 3 * k = v "resBase" + 1 + 3 * (v "j" * v "w4" + k) := by
  unfold copyBase; ring

/-- the copy's action on any label: XOR of the window's bits into the address band -/
theorem copy_addr (h : Layout v) (g : Nat → Bool) (i : Nat) (hi : i < v "w4") :
    cascActS (copyBase v) 3 (v "addrBase") 1 (v "w4") g (v "addrBase" + i) =
      xor (g (v "addrBase" + i)) (g (v "resBase" + 1 + 3 * (v "j" * v "w4" + i))) := by
  rw [show v "addrBase" + i = v "addrBase" + 1 * i by omega,
    cascActS_at _ _ _ _ _ _ i hi (copy_sep v h) (fun a b _ _ hab ↦ by omega),
    show v "addrBase" + 1 * i = v "addrBase" + i by omega, copy_control]

theorem copy_off (g : Nat → Bool) (q : Nat) (hq : ∀ i, i < v "w4" → q ≠ v "addrBase" + i) :
    cascActS (copyBase v) 3 (v "addrBase") 1 (v "w4") g q = g q :=
  cascActS_off _ _ _ _ _ _ q (fun i hi ↦ by rw [Nat.one_mul]; exact hq i hi)

theorem g1_addr (h : Layout v) (i : Nat) (hi : i < v "w4") :
    g1 v sp acc res (v "addrBase" + i) = (addr v res).testBit i := by
  have hjw : (v "j" + 1) * v "w4" ≤ v "W4" * v "w4" := Nat.mul_le_mul_right _ h.j_lt
  rw [Nat.add_mul, Nat.one_mul] at hjw
  unfold g1
  rw [copy_addr v h _ i hi, lab0_addr v sp acc res h i hi,
    lab0_res v sp acc res h _ (by omega), Bool.false_xor]
  unfold addr
  exact (window_bit v res i hi).symm

theorem g1_off (q : Nat) (hq : ∀ i, i < v "w4" → q ≠ v "addrBase" + i) :
    g1 v sp acc res q = lab0 v sp acc res q :=
  copy_off v _ q hq

theorem g1_pp (h : Layout v) (s : Nat) (hs : s < 2 ^ v "w4") :
    g1 v sp acc res (v "ppBase" + s) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g1_off v sp acc res _ (fun i hi ↦ by omega)]
  exact lab0_pp v sp acc res h s hs

theorem g1_reg (h : Layout v) (q : Nat) (hq : q < v "addrBase") :
    g1 v sp acc res q = lab0 v sp acc res q :=
  g1_off v sp acc res _ (fun i hi ↦ by omega)

theorem g1_rec (h : Layout v) (q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + stepSize v) :
    g1 v sp acc res q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g1_off v sp acc res _ (fun i hi ↦ by omega)]
  exact lab0_rec v sp acc res h q hq

/-! ### the lookups -/

/-- a lookup's action leaves every wire but its output rail alone -/
theorem lookupPPAct_off (a W ab pp pb st tOff : Nat) (tb : Nat → Nat) (g : Nat → Bool)
    (av : Nat) (ha : 0 < a) (hst : 0 < st) (hpa : pb + st * W ≤ ab) (hap : ab + a ≤ pp)
    (hz : ∀ S, S < 2 ^ a → g (pp + S) = false)
    (haddr : ∀ j, j < a → g (ab + j) = av.testBit j)
    (q : Nat) (hq : ∀ j, j < W → q ≠ pb + st * j) :
    lookupPPAct a W ab pp pb st tOff tb g q = g q := by
  rcases Nat.lt_or_ge q pp with hlt | hge
  · unfold lookupPPAct
    rw [FixesOn_relAct a ab pp _ q hlt,
      (tbl_outer_fold tb tOff pp pb st W hst (by omega) _ (2 ^ a)).1 q hq,
      FixesOn_ppAct a ab pp g q hlt]
  · rcases Nat.lt_or_ge q (pp + 2 ^ a) with hlt2 | hge2
    · obtain ⟨S, hS, rfl⟩ : ∃ S, S < 2 ^ a ∧ q = pp + S := ⟨q - pp, by omega, by omega⟩
      rw [(lookupPPAct_bands a W ab pp pb st tOff av tb g ha hst hpa hap hz haddr).2.1 S hS,
        hz S hS]
    · unfold lookupPPAct
      rw [Frames_fixes (Frames_relAct a ab pp hap) _ q hge2,
        (tbl_outer_fold tb tOff pp pb st W hst (by omega) _ (2 ^ a)).1 q hq,
        Frames_fixes (Frames_ppAct a ab pp ha hap) _ q hge2]

theorem lookup_geo (h : Layout v) :
    0 < v "w4" ∧ v "accBase" + 3 * (v "f" + 1) ≤ v "addrBase" ∧
    v "addrBase" + v "w4" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "w4" ≤ v "cb" := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  exact ⟨by have := h.w2; omega, by omega, hap, by omega⟩

theorem g2_off (h : Layout v) (q : Nat) (hq : ∀ k, k < v "f" + 1 → q ≠ v "accBase" + 3 * k) :
    g2 v tanf sp acc res q = g1 v sp acc res q := by
  obtain ⟨hw, hpa, hap, hpc⟩ := lookup_geo v h
  exact lookupPPAct_off _ _ _ _ _ _ _ _ _ (addr v res) hw (by decide) hpa hap
    (g1_pp v sp acc res h) (g1_addr v sp acc res h) q hq

theorem g2_addr (h : Layout v) (i : Nat) (hi : i < v "w4") :
    g2 v tanf sp acc res (v "addrBase" + i) = (addr v res).testBit i := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g2_off v tanf sp acc res h _ (fun k hk ↦ by omega)]
  exact g1_addr v sp acc res h i hi

theorem g2_pp (h : Layout v) (s : Nat) (hs : s < 2 ^ v "w4") :
    g2 v tanf sp acc res (v "ppBase" + s) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g2_off v tanf sp acc res h _ (fun k hk ↦ by omega)]
  exact g1_pp v sp acc res h s hs

theorem g2_rail0 (h : Layout v) (k : Nat) (hk : k < v "f" + 1) :
    g2 v tanf sp acc res (v "accBase" + 3 * k) = (t1 v tanf res).testBit k := by
  obtain ⟨hw, hpa, hap, hpc⟩ := lookup_geo v h
  unfold g2
  rw [(lookupPPAct_bands _ _ _ _ _ _ _ (addr v res) tanf _ hw (by decide) hpa hap
    (g1_pp v sp acc res h) (g1_addr v sp acc res h)).2.2 k hk]
  rw [g1_reg v sp acc res h _ (by omega), lab0_rail0 _ _ _ _ k hk, Bool.false_xor]
  rfl

theorem g2_rail1 (h : Layout v) (k : Nat) (hk : k < v "f" + 1) :
    g2 v tanf sp acc res (v "accBase" + (3 * k + 1)) = acc.testBit k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g2_off v tanf sp acc res h _ (fun k hk ↦ by omega), g1_reg v sp acc res h _ (by omega)]
  exact lab0_rail1 v sp acc res k hk

theorem g2_rail2 (h : Layout v) (k : Nat) (hk : k < v "f" + 2) :
    g2 v tanf sp acc res (v "accBase" + (3 * k + 2)) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g2_off v tanf sp acc res h _ (fun k hk ↦ by omega), g1_reg v sp acc res h _ (by omega)]
  exact lab0_rail2 v sp acc res k hk

theorem g2_rec (h : Layout v) (q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + stepSize v) :
    g2 v tanf sp acc res q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g2_off v tanf sp acc res h _ (fun k hk ↦ by omega)]
  exact g1_rec v sp acc res h q hq

/-! ### the subtraction -/

theorem sub_width (h : Layout v) : v "f" - 1 + 1 = v "f" ∧ v "f" - 1 + 2 = v "f" + 1 := by
  have := h.f1; omega

theorem g2_clean (h : Layout v) : ∀ j, j ≤ v "f" - 1 + 1 →
    g2 v tanf sp acc res (v "accBase" + 3 * j + 2) = false := by
  intro j hj
  rw [show v "accBase" + 3 * j + 2 = v "accBase" + (3 * j + 2) by omega]
  exact g2_rail2 v tanf sp acc res h j (by have := h.f1; omega)

theorem g3_rail0 (h : Layout v) (k : Nat) (hk : k < v "f" + 1) :
    g3 v tanf sp acc res (v "accBase" + 3 * k) = (t1 v tanf res).testBit k := by
  unfold g3
  rw [final_read _ _ _ (g2_clean v tanf sp acc res h) k (by have := h.f1; omega)]
  exact g2_rail0 v tanf sp acc res h k hk

theorem g3_rail1 (h : Layout v) (k : Nat) (hk : k < v "f" + 1) :
    g3 v tanf sp acc res (v "accBase" + (3 * k + 1)) = (bsum v tanf acc res).testBit k := by
  have hf := h.f1
  unfold g3
  rw [show v "accBase" + (3 * k + 1) = v "accBase" + 3 * k + 1 by omega,
    final_target_sum _ _ _ (g2_clean v tanf sp acc res h) (t1 v tanf res) acc
      (fun j hj ↦ g2_rail0 v tanf sp acc res h j (by omega))
      (fun j hj ↦ by
        rw [show v "accBase" + 3 * j + 1 = v "accBase" + (3 * j + 1) by omega]
        exact g2_rail1 v tanf sp acc res h j (by omega)) k (by omega)]
  unfold bsum
  rw [Nat.testBit_mod_two_pow, Nat.add_comm]
  simp [hk]

theorem g3_rail2 (h : Layout v) (k : Nat) (hk : k < v "f" + 1) :
    g3 v tanf sp acc res (v "accBase" + (3 * k + 2)) = false := by
  unfold g3
  rw [show v "accBase" + (3 * k + 2) = v "accBase" + 3 * k + 2 by omega]
  exact final_carry _ _ _ (g2_clean v tanf sp acc res h) k (by have := h.f1; omega)

theorem g3_off (h : Layout v) (q : Nat)
    (hq : ∀ k, k < v "f" + 1 →
      q ≠ v "accBase" + 3 * k ∧ q ≠ v "accBase" + (3 * k + 1) ∧ q ≠ v "accBase" + (3 * k + 2)) :
    g3 v tanf sp acc res q = g2 v tanf sp acc res q := by
  unfold g3
  refine final_rest _ _ _ (g2_clean v tanf sp acc res h) q (fun j hj ↦ ?_)
  have := hq j (by have := h.f1; omega)
  omega

theorem g3_flag (h : Layout v) : g3 v tanf sp acc res (flag v) = false := by
  rw [g3_off v tanf sp acc res h _ (fun k hk ↦ by rw [flag_eq]; omega), flag_eq]
  exact g2_rail2 v tanf sp acc res h (v "f" + 1) (by omega)

theorem g3_addr (h : Layout v) (i : Nat) (hi : i < v "w4") :
    g3 v tanf sp acc res (v "addrBase" + i) = (addr v res).testBit i := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g3_off v tanf sp acc res h _ (fun k hk ↦ by omega)]
  exact g2_addr v tanf sp acc res h i hi

theorem g3_pp (h : Layout v) (s : Nat) (hs : s < 2 ^ v "w4") :
    g3 v tanf sp acc res (v "ppBase" + s) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g3_off v tanf sp acc res h _ (fun k hk ↦ by omega)]
  exact g2_pp v tanf sp acc res h s hs

theorem g3_rec (h : Layout v) (q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + stepSize v) :
    g3 v tanf sp acc res q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g3_off v tanf sp acc res h _ (fun k hk ↦ by omega)]
  exact g2_rec v tanf sp acc res h q hq

/-! ### the first readout -/

theorem mx1_sep (h : Layout v) :
    ∀ a b, a < v "f" + 1 → b < v "f" + 1 → v "accBase" + 3 * a ≠ mx1Base v + b := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, -⟩ := bands v h
  intro a b ha hb
  omega

theorem mx1_in_band (h : Layout v) (k : Nat) (hk : k < v "f" + 1) :
    v "cb" ≤ mx1Base v + k ∧ mx1Base v + k < v "cb" + stepSize v := by
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have := h.f1
  omega

theorem g4_rail0 (h : Layout v) (m1 k : Nat) (hk : k < v "f" + 1) :
    g4 v tanf sp acc res m1 (v "accBase" + 3 * k) = false :=
  branch_data _ _ _ _ _ _ (by decide) (mx1_sep v h) k hk

theorem g4_rec (m1 k : Nat) (hk : k < v "f" + 1) :
    g4 v tanf sp acc res m1 (mx1Base v + k) = m1.testBit k :=
  branch_record _ _ _ _ _ _ k hk

theorem g4_off (m1 q : Nat) (hd : ∀ k, k < v "f" + 1 → q ≠ v "accBase" + 3 * k)
    (hr : ∀ k, k < v "f" + 1 → q ≠ mx1Base v + k) :
    g4 v tanf sp acc res m1 q = g3 v tanf sp acc res q :=
  branch_off _ _ _ _ _ _ _ hd hr

theorem g4_rail1 (h : Layout v) (m1 k : Nat) (hk : k < v "f" + 1) :
    g4 v tanf sp acc res m1 (v "accBase" + (3 * k + 1)) = (bsum v tanf acc res).testBit k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, -⟩ := bands v h
  rw [g4_off v tanf sp acc res m1 _ (fun k hk ↦ by omega) (fun k hk ↦ by omega)]
  exact g3_rail1 v tanf sp acc res h k hk

theorem g4_rail2 (h : Layout v) (m1 k : Nat) (hk : k < v "f" + 1) :
    g4 v tanf sp acc res m1 (v "accBase" + (3 * k + 2)) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, -⟩ := bands v h
  rw [g4_off v tanf sp acc res m1 _ (fun k hk ↦ by omega) (fun k hk ↦ by omega)]
  exact g3_rail2 v tanf sp acc res h k hk

theorem g4_flag (h : Layout v) (m1 : Nat) : g4 v tanf sp acc res m1 (flag v) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, -⟩ := bands v h
  rw [g4_off v tanf sp acc res m1 _ (fun k hk ↦ by rw [flag_eq]; omega)
    (fun k hk ↦ by rw [flag_eq]; omega)]
  exact g3_flag v tanf sp acc res h

/-- the readout's phase on a member: the first lookup's word against the outcome -/
theorem g3_phase (h : Layout v) (m1 : Nat) :
    phase (v "accBase") 3 (v "f" + 1) m1 (g3 v tanf sp acc res) =
      ∏ k ∈ Finset.range (v "f" + 1),
        if m1.testBit k then (if (t1 v tanf res).testBit k then (-1 : ℂ) else 1) else 1 := by
  unfold phase
  refine Finset.prod_congr rfl (fun k hk ↦ ?_)
  rw [g3_rail0 v tanf sp acc res h k (Finset.mem_range.mp hk)]

/-! ### the sign copy -/

theorem g5_flag (h : Layout v) (m1 : Nat) :
    g5 v tanf sp acc res m1 (flag v) = wrapB v tanf acc res := by
  unfold g5
  rw [update_apply, if_pos rfl, g4_flag v tanf sp acc res h m1, Bool.false_xor,
    show v "accBase" + (3 * v "f" + 1) = v "accBase" + (3 * v "f" + 1) from rfl,
    g4_rail1 v tanf sp acc res h m1 (v "f") (by omega)]
  rfl

theorem g5_off (m1 q : Nat) (hq : q ≠ flag v) :
    g5 v tanf sp acc res m1 q = g4 v tanf sp acc res m1 q := by
  unfold g5
  rw [update_apply, if_neg hq]

/-! ### the conditional add-back -/

theorem addback_geo (h : Layout v) :
    HoareConstAddCoherent.LayoutAt true (v "dim") (v "accBase") (v "f" + 1) (nextBase v)
      (ModAddBackRow.flagW (v "f")) := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have hf := h.f1
  have hlk : 0 ≤ lk v := Nat.zero_le _
  refine ⟨by omega, by omega, by omega, fun _ ↦ ⟨?_, ?_⟩⟩
  · rw [flagW_eq]; omega
  · simp only [ModAddBackRow.flagW]; omega

theorem nextBase_in_band (h : Layout v) (k : Nat) (hk : k < v "f" + 1) :
    v "cb" ≤ nextBase v + k ∧ nextBase v + k < v "cb" + stepSize v := by
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have := h.f1
  omega

theorem g5_rec (h : Layout v) (m1 q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + stepSize v)
    (hm : ∀ k, k < v "f" + 1 → q ≠ mx1Base v + k) : g5 v tanf sp acc res m1 q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g5_off v tanf sp acc res m1 q (by rw [flag_eq]; omega),
    g4_off v tanf sp acc res m1 q (fun k hk ↦ by omega) hm]
  exact g3_rec v tanf sp acc res h q hq

/-- the conditional adder's label shape, at the member's own register word -/
theorem g5_shape (h : Layout v) (m1 : Nat) : ∀ q, q < v "dim" →
    g5 v tanf sp acc res m1 q =
      labIn true (v "accBase") (v "f" + 1) (nextBase v) (ModAddBackRow.flagW (v "f"))
        (bitWord (g5 v tanf sp acc res m1) (v "dim")) (wrapN v tanf acc res)
        (bsum v tanf acc res) q := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have hf := h.f1
  refine labIn_of_facts true (v "dim") (v "accBase") (v "f" + 1) (nextBase v) _ _ _ _
    (fun _ ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun k hk ↦ ?_)
  · rw [wrapN_testBit]
    exact g5_flag v tanf sp acc res h m1
  · rw [g5_off v tanf sp acc res m1 _ (by rw [flag_eq]; omega)]
    exact g4_rail0 v tanf sp acc res h m1 i hi
  · rw [g5_off v tanf sp acc res m1 _ (by rw [flag_eq]; omega)]
    exact g4_rail1 v tanf sp acc res h m1 i hi
  · rw [g5_off v tanf sp acc res m1 _ (by rw [flag_eq]; omega)]
    exact g4_rail2 v tanf sp acc res h m1 i hi
  · exact g5_rec v tanf sp acc res h m1 _ (nextBase_in_band v h k (by omega))
      (fun j hj ↦ by omega)

theorem amount_true (s d : Nat) : amount true s d = s * d := by simp [amount]

theorem g6_rail0 (h : Layout v) (m1 k : Nat) (hk : k < v "f" + 1) :
    g6 v tanf sp acc res m1 (v "accBase" + 3 * k) = false :=
  labOut_rail0 true _ _ _ _ _ _ _ _ k hk

theorem g6_rail1 (h : Layout v) (m1 k : Nat) (hk : k < v "f" + 1) :
    g6 v tanf sp acc res m1 (v "accBase" + (3 * k + 1)) = (accOut v tanf acc res).testBit k := by
  unfold g6
  rw [labOut_rail1 true _ _ _ _ _ _ _ _ k hk, amount_true]
  rfl

theorem g6_rail2 (h : Layout v) (m1 k : Nat) (hk : k < v "f" + 1) :
    g6 v tanf sp acc res m1 (v "accBase" + (3 * k + 2)) = false :=
  labOut_rail2 true _ _ _ _ _ _ _ _ k hk

theorem g6_flag (h : Layout v) (m1 : Nat) :
    g6 v tanf sp acc res m1 (flag v) = wrapB v tanf acc res := by
  unfold g6
  rw [flag, labOut_flag _ _ _ _ _ _ _ _ (by simp only [ModAddBackRow.flagW]; omega)]
  exact wrapN_testBit v tanf acc res

/-- outside its rails, its flag and its records the add-back leaves the member's bits -/
theorem g6_off (h : Layout v) (m1 q : Nat) (hq : q < v "dim")
    (hreg : ¬ (v "accBase" ≤ q ∧ q < v "accBase" + 3 * (v "f" + 1)))
    (hfl : q ≠ flag v) (hrec : ¬ (nextBase v ≤ q ∧ q < nextBase v + v "f")) :
    g6 v tanf sp acc res m1 q = g5 v tanf sp acc res m1 q := by
  unfold g6 labOut labIn
  rw [if_neg hreg, if_neg (fun hh ↦ hfl hh.2),
    if_neg (by simpa using hrec), testBit_bitWord _ _ q hq]

theorem g6_addr (h : Layout v) (m1 i : Nat) (hi : i < v "w4") :
    g6 v tanf sp acc res m1 (v "addrBase" + i) = (addr v res).testBit i := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  rw [g6_off v tanf sp acc res h m1 _ (by omega) (by omega) (by rw [flag_eq]; omega)
    (by omega), g5_off v tanf sp acc res m1 _ (by rw [flag_eq]; omega),
    g4_off v tanf sp acc res m1 _ (fun k hk ↦ by omega) (fun k hk ↦ by omega)]
  exact g3_addr v tanf sp acc res h i hi

theorem g6_pp (h : Layout v) (m1 s : Nat) (hs : s < 2 ^ v "w4") :
    g6 v tanf sp acc res m1 (v "ppBase" + s) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  rw [g6_off v tanf sp acc res h m1 _ (by omega) (by omega) (by rw [flag_eq]; omega)
    (by omega), g5_off v tanf sp acc res m1 _ (by rw [flag_eq]; omega),
    g4_off v tanf sp acc res m1 _ (fun k hk ↦ by omega) (fun k hk ↦ by omega)]
  exact g3_pp v tanf sp acc res h s hs

/-- a record wire the add-back and the first readout did not write is still clean -/
theorem g6_rec (h : Layout v) (m1 q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + stepSize v)
    (hm : ∀ k, k < v "f" + 1 → q ≠ mx1Base v + k)
    (hn : ¬ (nextBase v ≤ q ∧ q < nextBase v + v "f")) :
    g6 v tanf sp acc res m1 q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g6_off v tanf sp acc res h m1 _ (by omega) (by omega) (by rw [flag_eq]; omega) hn]
  exact g5_rec v tanf sp acc res h m1 q hq hm

theorem g6_mx1 (h : Layout v) (m1 k : Nat) (hk : k < v "f" + 1) :
    g6 v tanf sp acc res m1 (mx1Base v + k) = m1.testBit k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have hin := mx1_in_band v h k hk
  rw [g6_off v tanf sp acc res h m1 _ (by omega) (by omega) (by rw [flag_eq]; omega)
    (by omega), g5_off v tanf sp acc res m1 _ (by rw [flag_eq]; omega)]
  exact g4_rec v tanf sp acc res m1 k hk

/-! ### the flag readout -/

theorem fix_in_band (h : Layout v) : v "cb" ≤ fixSlot v ∧ fixSlot v < v "cb" + stepSize v := by
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have := h.f1
  omega

theorem g6_fix (h : Layout v) (m1 : Nat) : g6 v tanf sp acc res m1 (fixSlot v) = false := by
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  exact g6_rec v tanf sp acc res h m1 _ (fix_in_band v h) (fun k hk ↦ by omega) (by omega)

theorem flag_fix_sep (h : Layout v) : flag v ≠ fixSlot v := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have := fix_in_band v h
  rw [flag_eq]; omega

theorem g7_flag (h : Layout v) (m1 m : Nat) : g7 v tanf sp acc res m1 m (flag v) = false := by
  have := branch_data (flag v) 1 (fixSlot v) 1 m (g6 v tanf sp acc res m1) (by decide)
    (fun a b ha hb ↦ by
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      simpa using flag_fix_sep v h) 0 (by omega)
  simpa using this

theorem g7_fix (m1 m : Nat) : g7 v tanf sp acc res m1 m (fixSlot v) = m.testBit 0 := by
  have := branch_record (flag v) 1 (fixSlot v) 1 m (g6 v tanf sp acc res m1) 0 (by omega)
  simpa using this

theorem g7_off (m1 m q : Nat) (hf : q ≠ flag v) (hx : q ≠ fixSlot v) :
    g7 v tanf sp acc res m1 m q = g6 v tanf sp acc res m1 q :=
  branch_off _ _ _ _ _ _ _ (fun k hk ↦ by simpa [show k = 0 by omega] using hf)
    (fun k hk ↦ by simpa [show k = 0 by omega] using hx)

/-- the flag readout's phase on a member: the sign bit against the outcome -/
theorem g6_phase (h : Layout v) (m1 m : Nat) :
    phase (flag v) 1 1 m (g6 v tanf sp acc res m1) =
      if m.testBit 0 then (if wrapB v tanf acc res then (-1 : ℂ) else 1) else 1 := by
  unfold phase
  rw [Finset.prod_range_one, Nat.mul_zero, Nat.add_zero, g6_flag v tanf sp acc res h m1]

/-! ### the second lookup and readout -/

theorem g7_rail0 (h : Layout v) (m1 m k : Nat) (hk : k < v "f" + 1) :
    g7 v tanf sp acc res m1 m (v "accBase" + 3 * k) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hfix := fix_in_band v h
  rw [g7_off v tanf sp acc res m1 m _ (by rw [flag_eq]; omega) (by omega)]
  exact g6_rail0 v tanf sp acc res h m1 k hk

theorem g7_rail1 (h : Layout v) (m1 m k : Nat) (hk : k < v "f" + 1) :
    g7 v tanf sp acc res m1 m (v "accBase" + (3 * k + 1)) =
      (accOut v tanf acc res).testBit k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hfix := fix_in_band v h
  rw [g7_off v tanf sp acc res m1 m _ (by rw [flag_eq]; omega) (by omega)]
  exact g6_rail1 v tanf sp acc res h m1 k hk

theorem g7_rail2 (h : Layout v) (m1 m k : Nat) (hk : k < v "f" + 1) :
    g7 v tanf sp acc res m1 m (v "accBase" + (3 * k + 2)) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hfix := fix_in_band v h
  rw [g7_off v tanf sp acc res m1 m _ (by rw [flag_eq]; omega) (by omega)]
  exact g6_rail2 v tanf sp acc res h m1 k hk

theorem g7_addr (h : Layout v) (m1 m i : Nat) (hi : i < v "w4") :
    g7 v tanf sp acc res m1 m (v "addrBase" + i) = (addr v res).testBit i := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hfix := fix_in_band v h
  rw [g7_off v tanf sp acc res m1 m _ (by rw [flag_eq]; omega) (by omega)]
  exact g6_addr v tanf sp acc res h m1 i hi

theorem g7_pp (h : Layout v) (m1 m s : Nat) (hs : s < 2 ^ v "w4") :
    g7 v tanf sp acc res m1 m (v "ppBase" + s) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hfix := fix_in_band v h
  rw [g7_off v tanf sp acc res m1 m _ (by rw [flag_eq]; omega) (by omega)]
  exact g6_pp v tanf sp acc res h m1 s hs

theorem g7_rec (h : Layout v) (m1 m q : Nat)
    (hq : tailBase v ≤ q ∧ q < v "cb" + stepSize v) :
    g7 v tanf sp acc res m1 m q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  rw [g7_off v tanf sp acc res m1 m q (by rw [flag_eq]; omega) (by omega)]
  exact g6_rec v tanf sp acc res h m1 q (by omega) (fun k hk ↦ by omega) (by omega)

theorem g7_mx1 (h : Layout v) (m1 m k : Nat) (hk : k < v "f" + 1) :
    g7 v tanf sp acc res m1 m (mx1Base v + k) = m1.testBit k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have hmxk := mx1_in_band v h k hk
  rw [g7_off v tanf sp acc res m1 m _ (by rw [flag_eq]; omega) (by omega)]
  exact g6_mx1 v tanf sp acc res h m1 k hk

theorem g8_off (h : Layout v) (m1 q : Nat)
    (hq : ∀ k, k < v "f" + 1 → q ≠ v "accBase" + 3 * k) :
    g8 v tanf sp acc res m1 q = g7 v tanf sp acc res m1 1 q := by
  obtain ⟨hw, hpa, hap, hpc⟩ := lookup_geo v h
  exact lookupPPAct_off _ _ _ _ _ _ _ _ _ (addr v res) hw (by decide) hpa hap
    (g7_pp v tanf sp acc res h m1 1) (g7_addr v tanf sp acc res h m1 1) q hq

theorem g8_rail0 (h : Layout v) (m1 k : Nat) (hk : k < v "f" + 1) :
    g8 v tanf sp acc res m1 (v "accBase" + 3 * k) = (t2 v tanf res).testBit k := by
  obtain ⟨hw, hpa, hap, hpc⟩ := lookup_geo v h
  unfold g8
  rw [(lookupPPAct_bands _ _ _ _ _ _ _ (addr v res) tanf _ hw (by decide) hpa hap
    (g7_pp v tanf sp acc res h m1 1) (g7_addr v tanf sp acc res h m1 1)).2.2 k hk,
    g7_rail0 v tanf sp acc res h m1 1 k hk, Bool.false_xor]
  rfl

theorem g8_rail1 (h : Layout v) (m1 k : Nat) (hk : k < v "f" + 1) :
    g8 v tanf sp acc res m1 (v "accBase" + (3 * k + 1)) =
      (accOut v tanf acc res).testBit k := by
  rw [g8_off v tanf sp acc res h m1 _ (fun j hj ↦ by omega)]
  exact g7_rail1 v tanf sp acc res h m1 1 k hk

theorem g8_rail2 (h : Layout v) (m1 k : Nat) (hk : k < v "f" + 1) :
    g8 v tanf sp acc res m1 (v "accBase" + (3 * k + 2)) = false := by
  rw [g8_off v tanf sp acc res h m1 _ (fun j hj ↦ by omega)]
  exact g7_rail2 v tanf sp acc res h m1 1 k hk

theorem g8_flag (h : Layout v) (m1 : Nat) : g8 v tanf sp acc res m1 (flag v) = false := by
  rw [g8_off v tanf sp acc res h m1 _ (fun j hj ↦ by rw [flag_eq]; omega)]
  exact g7_flag v tanf sp acc res h m1 1

theorem g8_rec (h : Layout v) (m1 q : Nat)
    (hq : tailBase v ≤ q ∧ q < v "cb" + stepSize v) :
    g8 v tanf sp acc res m1 q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  rw [g8_off v tanf sp acc res h m1 q (fun j hj ↦ by omega)]
  exact g7_rec v tanf sp acc res h m1 1 q hq

theorem mx2_sep (h : Layout v) :
    ∀ a b, a < v "f" + 1 → b < v "f" + 1 → v "accBase" + 3 * a ≠ mx2Base v + b := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  intro a b ha hb
  omega

theorem g10_rail0 (h : Layout v) (m1 m2 k : Nat) (hk : k < v "f" + 1) :
    g10 v tanf sp acc res m1 m2 (v "accBase" + 3 * k) = false :=
  branch_data _ _ _ _ _ _ (by decide) (mx2_sep v h) k hk

theorem g10_rec (m1 m2 k : Nat) (hk : k < v "f" + 1) :
    g10 v tanf sp acc res m1 m2 (mx2Base v + k) = m2.testBit k :=
  branch_record _ _ _ _ _ _ k hk

theorem g10_off (h : Layout v) (m1 m2 q : Nat)
    (hd : ∀ k, k < v "f" + 1 → q ≠ v "accBase" + 3 * k)
    (hr : ∀ k, k < v "f" + 1 → q ≠ mx2Base v + k) :
    g10 v tanf sp acc res m1 m2 q = g7 v tanf sp acc res m1 1 q := by
  rw [g10, branch_off _ _ _ _ _ _ _ hd hr, g8_off v tanf sp acc res h m1 q hd]

theorem g8_phase (h : Layout v) (m1 m2 : Nat) :
    phase (v "accBase") 3 (v "f" + 1) m2 (g8 v tanf sp acc res m1) =
      ∏ k ∈ Finset.range (v "f" + 1),
        if m2.testBit k then (if (t2 v tanf res).testBit k then (-1 : ℂ) else 1) else 1 := by
  unfold phase
  refine Finset.prod_congr rfl (fun k hk ↦ ?_)
  rw [g8_rail0 v tanf sp acc res h m1 k (Finset.mem_range.mp hk)]

theorem g11_rail0 (h : Layout v) (m1 m m2 k : Nat) (hk : k < v "f" + 1) :
    g11 v tanf sp acc res m1 m m2 (v "accBase" + 3 * k) = false := by
  unfold g11
  split
  · exact g7_rail0 v tanf sp acc res h m1 0 k hk
  · exact g10_rail0 v tanf sp acc res h m1 m2 k hk

/-- Off the cleared lookup rail and its record band, the conditional retains the flag branch. -/
theorem g11_off (h : Layout v) (m1 m m2 q : Nat) (hm : m < 2)
    (hd : ∀ k, k < v "f" + 1 → q ≠ v "accBase" + 3 * k)
    (hr : ∀ k, k < v "f" + 1 → q ≠ mx2Base v + k) :
    g11 v tanf sp acc res m1 m m2 q = g7 v tanf sp acc res m1 m q := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · rfl
  · exact g10_off v tanf sp acc res h m1 m2 q hd hr

theorem g11_addr (h : Layout v) (m1 m m2 i : Nat) (hm : m < 2) (hi : i < v "w4") :
    g11 v tanf sp acc res m1 m m2 (v "addrBase" + i) = (addr v res).testBit i := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  rw [g11_off v tanf sp acc res h m1 m m2 _ hm (fun k hk ↦ by omega)
    (fun k hk ↦ by omega)]
  exact g7_addr v tanf sp acc res h m1 m i hi

theorem g11_pp (h : Layout v) (m1 m m2 s : Nat) (hm : m < 2) (hs : s < 2 ^ v "w4") :
    g11 v tanf sp acc res m1 m m2 (v "ppBase" + s) = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  rw [g11_off v tanf sp acc res h m1 m m2 _ hm (fun k hk ↦ by omega)
    (fun k hk ↦ by omega)]
  exact g7_pp v tanf sp acc res h m1 m s hs

theorem g11_mx1 (h : Layout v) (m1 m m2 k : Nat) (hm : m < 2) (hk : k < v "f" + 1) :
    g11 v tanf sp acc res m1 m m2 (mx1Base v + k) = m1.testBit k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have hmxk := mx1_in_band v h k hk
  rw [g11_off v tanf sp acc res h m1 m m2 _ hm (fun j hj ↦ by omega)
    (fun j hj ↦ by omega)]
  exact g7_mx1 v tanf sp acc res h m1 m k hk

theorem g11_mx2 (h : Layout v) (m1 m m2 k : Nat) (hk : k < v "f" + 1) :
    g11 v tanf sp acc res m1 m m2 (mx2Base v + k) =
      if m = 0 then false else m2.testBit k := by
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  unfold g11
  split
  · exact g7_rec v tanf sp acc res h m1 0 _ (by omega)
  · exact g10_rec v tanf sp acc res m1 m2 k hk

theorem g11_rec (h : Layout v) (m1 m m2 q : Nat) (hm : m < 2)
    (hq : relBase v ≤ q ∧ q < v "cb" + stepSize v) :
    g11 v tanf sp acc res m1 m m2 q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  rw [g11_off v tanf sp acc res h m1 m m2 q hm (fun k hk ↦ by omega)
    (fun k hk ↦ by omega)]
  exact g7_rec v tanf sp acc res h m1 m q (by omega)

/-! ### the two power products and releases -/

theorem split_geo (h : Layout v) :
    0 < half v ∧ 0 < rest v ∧ half v + rest v = v "w4" ∧
    v "addrBase" + half v ≤ v "ppBase" ∧
    v "addrBase" + half v + rest v ≤ v "ppBase" + 2 ^ half v ∧
    v "ppBase" + 2 ^ half v + 2 ^ rest v ≤ v "cb" := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hh := h.half_pos
  have hr := h.rest_pos
  have he := h.halves
  have hs := h.sum
  have hpl := Nat.two_pow_pos (half v)
  have hph := Nat.two_pow_pos (rest v)
  omega

theorem g12_off (h : Layout v) (m1 m m2 q : Nat) (hq : ¬ ppOut (v "ppBase") (half v) q) :
    g12 v tanf sp acc res m1 m m2 q = g11 v tanf sp acc res m1 m m2 q :=
  ppAct_off _ _ _ h.half_pos (split_geo v h).2.2.2.1 _ q hq

theorem g13_off (h : Layout v) (m1 m m2 q : Nat)
    (hq : ¬ ppOut (v "ppBase" + 2 ^ half v) (rest v) q) :
    g13 v tanf sp acc res m1 m m2 q = g12 v tanf sp acc res m1 m m2 q :=
  ppAct_off _ _ _ h.rest_pos (split_geo v h).2.2.2.2.1 _ q hq

theorem g13_out (h : Layout v) (m1 m m2 q : Nat)
    (hl : ¬ ppOut (v "ppBase") (half v) q)
    (hh : ¬ ppOut (v "ppBase" + 2 ^ half v) (rest v) q) :
    g13 v tanf sp acc res m1 m m2 q = g11 v tanf sp acc res m1 m m2 q := by
  rw [g13_off v tanf sp acc res h m1 m m2 q hh, g12_off v tanf sp acc res h m1 m m2 q hl]

theorem g13_addr (h : Layout v) (m1 m m2 i : Nat) (hm : m < 2) (hi : i < v "w4") :
    g13 v tanf sp acc res m1 m m2 (v "addrBase" + i) = (addr v res).testBit i := by
  have hap := h.addr_pp
  have hpl := Nat.two_pow_pos (half v)
  rw [g13_out v tanf sp acc res h m1 m m2 _
    (by rintro ⟨s, hs, he⟩; omega) (by rintro ⟨s, hs, he⟩; omega)]
  exact g11_addr v tanf sp acc res h m1 m m2 i hm hi

theorem g12_low (h : Layout v) (m1 m m2 s : Nat) (hm : m < 2) (hs : s < 2 ^ half v) :
    g12 v tanf sp acc res m1 m m2 (v "ppBase" + s) = ppUpto (addr v res) s (half v) := by
  have he := h.halves
  have hsum := h.sum
  have hph := Nat.two_pow_pos (rest v)
  exact (ppAct_bands _ _ _ (addr v res) h.half_pos (split_geo v h).2.2.2.1 _
    (fun j hj ↦ g11_pp v tanf sp acc res h m1 m m2 j hm (by omega))
    (fun j hj ↦ g11_addr v tanf sp acc res h m1 m m2 j hm (by omega))).1 s hs

theorem g13_low (h : Layout v) (m1 m m2 s : Nat) (hm : m < 2) (hs : s < 2 ^ half v) :
    g13 v tanf sp acc res m1 m m2 (v "ppBase" + s) = ppUpto (addr v res) s (half v) := by
  rw [g13_off v tanf sp acc res h m1 m m2 _ (by rintro ⟨t, ht, he⟩; omega)]
  exact g12_low v tanf sp acc res h m1 m m2 s hm hs

theorem addr_high_bit (i : Nat) :
    (addr v res / 2 ^ half v).testBit i = (addr v res).testBit (half v + i) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem g13_high (h : Layout v) (m1 m m2 s : Nat) (hm : m < 2) (hs : s < 2 ^ rest v) :
    g13 v tanf sp acc res m1 m m2 (v "ppBase" + 2 ^ half v + s) =
      ppUpto (addr v res / 2 ^ half v) s (rest v) := by
  have he := h.halves
  have hsum := h.sum
  have hap := h.addr_pp
  apply (ppAct_bands _ _ _ (addr v res / 2 ^ half v) h.rest_pos
    (split_geo v h).2.2.2.2.1 _ ?_ ?_).1 s hs
  · intro j hj
    rw [g12_off v tanf sp acc res h m1 m m2 _ (by rintro ⟨t, ht, he⟩; omega)]
    simpa only [Nat.add_assoc] using
      g11_pp v tanf sp acc res h m1 m m2 (2 ^ half v + j) hm (by omega)
  · intro j hj
    rw [g12_off v tanf sp acc res h m1 m m2 _ (by rintro ⟨t, ht, he⟩; omega),
      addr_high_bit]
    simpa only [Nat.add_assoc] using
      g11_addr v tanf sp acc res h m1 m m2 (half v + j) hm (by omega)

theorem g13_record (h : Layout v) (m1 m m2 q : Nat) (hq : v "cb" ≤ q) :
    g13 v tanf sp acc res m1 m m2 q = g11 v tanf sp acc res m1 m m2 q := by
  have hpc := (split_geo v h).2.2.2.2.2
  have hph := Nat.two_pow_pos (rest v)
  exact g13_out v tanf sp acc res h m1 m m2 q
    (by rintro ⟨s, hs, he⟩; omega) (by rintro ⟨s, hs, he⟩; omega)

theorem g14_off (h : Layout v) (m1 m m2 q : Nat) (hq : ¬ ppOut (v "ppBase") (half v) q) :
    g14 v tanf sp acc res m1 m m2 q = g13 v tanf sp acc res m1 m m2 q :=
  relAct_off _ _ _ (split_geo v h).2.2.2.1 _ q hq

theorem g15_off (h : Layout v) (m1 m m2 q : Nat)
    (hq : ¬ ppOut (v "ppBase" + 2 ^ half v) (rest v) q) :
    g15 v tanf sp acc res m1 m m2 q = g14 v tanf sp acc res m1 m m2 q :=
  relAct_off _ _ _ (split_geo v h).2.2.2.2.1 _ q hq

theorem g14_low (h : Layout v) (m1 m m2 s : Nat) (hm : m < 2) (hs : s < 2 ^ half v) :
    g14 v tanf sp acc res m1 m m2 (v "ppBase" + s) = false := by
  have he := h.halves
  exact relAct_clears_pp _ _ _ (addr v res) s h.half_pos (split_geo v h).2.2.2.1 _ hs
    (fun t ht ↦ g13_low v tanf sp acc res h m1 m m2 t hm ht)
    (fun j hj ↦ g13_addr v tanf sp acc res h m1 m m2 j hm (by omega))

theorem g14_high (h : Layout v) (m1 m m2 s : Nat) (hm : m < 2) (hs : s < 2 ^ rest v) :
    g14 v tanf sp acc res m1 m m2 (v "ppBase" + 2 ^ half v + s) =
      ppUpto (addr v res / 2 ^ half v) s (rest v) := by
  rw [g14_off v tanf sp acc res h m1 m m2 _ (by rintro ⟨t, ht, he⟩; omega)]
  exact g13_high v tanf sp acc res h m1 m m2 s hm hs

theorem g14_addr (h : Layout v) (m1 m m2 i : Nat) (hm : m < 2) (hi : i < v "w4") :
    g14 v tanf sp acc res m1 m m2 (v "addrBase" + i) = (addr v res).testBit i := by
  have hap := h.addr_pp
  rw [g14_off v tanf sp acc res h m1 m m2 _ (by rintro ⟨t, ht, he⟩; omega)]
  exact g13_addr v tanf sp acc res h m1 m m2 i hm hi

theorem g15_high (h : Layout v) (m1 m m2 s : Nat) (hm : m < 2) (hs : s < 2 ^ rest v) :
    g15 v tanf sp acc res m1 m m2 (v "ppBase" + 2 ^ half v + s) = false := by
  have he := h.halves
  refine relAct_clears_pp _ _ _ (addr v res / 2 ^ half v) s h.rest_pos
    (split_geo v h).2.2.2.2.1 _ hs
    (fun t ht ↦ g14_high v tanf sp acc res h m1 m m2 t hm ht) ?_
  intro j hj
  rw [addr_high_bit]
  simpa only [Nat.add_assoc] using
    g14_addr v tanf sp acc res h m1 m m2 (half v + j) hm (by omega)

/-- The products and their releases restore every label, including all spectator wires. -/
theorem g15_eq (h : Layout v) (m1 m m2 : Nat) (hm : m < 2) :
    g15 v tanf sp acc res m1 m m2 = g11 v tanf sp acc res m1 m m2 := by
  funext q
  have hsum := h.sum
  have hph := Nat.two_pow_pos (rest v)
  by_cases hl : ppOut (v "ppBase") (half v) q
  · obtain ⟨s, hs, rfl⟩ := hl
    rw [g15_off v tanf sp acc res h m1 m m2 _ (by rintro ⟨t, ht, he⟩; omega),
      g14_low v tanf sp acc res h m1 m m2 s hm hs,
      g11_pp v tanf sp acc res h m1 m m2 s hm (by omega)]
  by_cases hh : ppOut (v "ppBase" + 2 ^ half v) (rest v) q
  · obtain ⟨s, hs, rfl⟩ := hh
    rw [g15_high v tanf sp acc res h m1 m m2 s hm hs]
    symm
    simpa only [Nat.add_assoc] using
      g11_pp v tanf sp acc res h m1 m m2 (2 ^ half v + s) hm (by omega)
  rw [g15_off v tanf sp acc res h m1 m m2 q hh,
    g14_off v tanf sp acc res h m1 m m2 q hl,
    g13_out v tanf sp acc res h m1 m m2 q hl hh]

/-! ### the uncopy -/

theorem g11_res (h : Layout v) (m1 m m2 k : Nat) (hm : m < 2) (hk : k < v "W4" * v "w4") :
    g11 v tanf sp acc res m1 m m2 (v "resBase" + 1 + 3 * k) = res.testBit k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  have hf := h.f1
  rw [g11_off v tanf sp acc res h m1 m m2 _ hm (fun j hj ↦ by omega)
      (fun j hj ↦ by omega),
    g7_off v tanf sp acc res m1 m _ (by rw [flag_eq]; omega) (by omega),
    g6_off v tanf sp acc res h m1 _ (by omega) (by omega) (by rw [flag_eq]; omega) (by omega),
    g5_off v tanf sp acc res m1 _ (by rw [flag_eq]; omega),
    g4_off v tanf sp acc res m1 _ (fun j hj ↦ by omega) (fun j hj ↦ by omega),
    g3_off v tanf sp acc res h _ (fun j hj ↦ by omega),
    g2_off v tanf sp acc res h _ (fun j hj ↦ by omega),
    g1_off v sp acc res _ (fun j hj ↦ by omega)]
  exact lab0_res v sp acc res h k hk

theorem g11_rail1 (h : Layout v) (m1 m m2 k : Nat) (hm : m < 2) (hk : k < v "f" + 1) :
    g11 v tanf sp acc res m1 m m2 (v "accBase" + (3 * k + 1)) =
      (accOut v tanf acc res).testBit k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  obtain ⟨hrb, hmx, hnx, hfx, htl, hcm, hm2, hrl, hend⟩ := bands v h
  rw [g11_off v tanf sp acc res h m1 m m2 _ hm (fun j hj ↦ by omega)
    (fun j hj ↦ by omega)]
  exact g7_rail1 v tanf sp acc res h m1 m k hk

theorem g16_off (h : Layout v) (m1 m m2 q : Nat) (hm : m < 2)
    (hq : ∀ i, i < v "w4" → q ≠ v "addrBase" + i) :
    g16 v tanf sp acc res m1 m m2 q = g11 v tanf sp acc res m1 m m2 q := by
  unfold g16
  rw [copy_off v _ q hq, g15_eq v tanf sp acc res h m1 m m2 hm]

theorem g16_addr (h : Layout v) (m1 m m2 i : Nat) (hm : m < 2) (hi : i < v "w4") :
    g16 v tanf sp acc res m1 m m2 (v "addrBase" + i) = false := by
  have hjw : (v "j" + 1) * v "w4" ≤ v "W4" * v "w4" :=
    Nat.mul_le_mul_right (v "w4") h.j_lt
  rw [Nat.add_mul, Nat.one_mul] at hjw
  unfold g16
  rw [copy_addr v h _ i hi, g15_eq v tanf sp acc res h m1 m m2 hm,
    g11_addr v tanf sp acc res h m1 m m2 i hm hi,
    g11_res v tanf sp acc res h m1 m m2 _ hm (by omega)]
  rw [show (addr v res).testBit i = res.testBit (v "j" * v "w4" + i) from window_bit v res i hi]
  exact Bool.xor_self _

theorem g16_rail1 (h : Layout v) (m1 m m2 k : Nat) (hm : m < 2) (hk : k < v "f" + 1) :
    g16 v tanf sp acc res m1 m m2 (v "accBase" + (3 * k + 1)) =
      (accOut v tanf acc res).testBit k := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  rw [g16_off v tanf sp acc res h m1 m m2 _ hm (fun j hj ↦ by omega)]
  exact g11_rail1 v tanf sp acc res h m1 m m2 k hm hk

end Pointwise

#verify_clean g2_rail0
#verify_clean g5_shape
#verify_clean g7_off
#verify_clean g8_rail0
#verify_clean g8_rail1
#verify_clean g8_phase
#verify_clean g11_mx1
#verify_clean g11_mx2
#verify_clean g13_low
#verify_clean g13_high
#verify_clean g13_record
#verify_clean g15_eq
#verify_clean g16_addr
#verify_clean g16_rail1

end FormalRV.Audit.Gidney2025.HoareLoop4StepCoherent
