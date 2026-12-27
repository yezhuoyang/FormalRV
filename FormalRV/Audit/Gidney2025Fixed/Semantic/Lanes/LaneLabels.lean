import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohCore

/-!
# The prime lanes' window labels

`K` lanes run the first loop of `K` primes at once: lane `k` has its own dlog, address and product
registers, its own table offset and its own prime's record band, and every lane reads the one
exponent register. Lane `k`'s loop-1 valuation `vk k` is the program's valuation with those five
names rebound; Gidney2025's window labels `lab (vk k) ..` describe its registers. The lanes'
master label `mlab` reads the exponent word on the exponent register, lane `k`'s window label on
lane `k`'s registers and record band, and the spectator word elsewhere; `own` names the lane a wire
belongs to, and its specification makes the lanes' regions disjoint.

The two facts every lane step uses: the master label is lane `k`'s window label over itself
(`mlab_view`, so Gidney2025's window core applies to lane `k` with the master label as its
spectator word), and lane `k`'s window label over the master label at another window count is
the master label with lane `k` moved (`mlab_move`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareLoop1Coherent
open FormalRV.QParamSpec.BasisCascade
open HoareLoop1LookupContract (recordStride)
open HoareLoop1CopyContract (width)

/-- the lanes: the program's valuation, the lane count, each lane's dlog, address and product
bases, table offset and record base, and the lane each wire belongs to -/
structure LaneSys where
  v : String → Nat
  K : Nat
  dl : Nat → Nat
  ad : Nat → Nat
  pp : Nat → Nat
  tO : Nat → Nat
  rc : Nat → Nat
  own : Nat → Option Nat

namespace LaneSys

variable (L : LaneSys)

/-- lane `k`'s loop-1 valuation -/
def vk (k : Nat) : String → Nat :=
  Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update L.v "dlogBase" (L.dl k))
    "addrBase" (L.ad k)) "ppBase" (L.pp k)) "tOff" (L.tO k)) "cb" (L.rc k)

theorem vk_ne (k : Nat) (s : String) (h : s ∉ ["dlogBase", "addrBase", "ppBase", "tOff", "cb"]) :
    L.vk k s = L.v s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [vk, Symbolic.Env.update, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2.1, ite_eq_right h.2.2.2.1,
    ite_eq_right h.2.2.2.2]

@[simp] theorem vk_dlog (k : Nat) : L.vk k "dlogBase" = L.dl k := by simp [vk, Symbolic.Env.update]
@[simp] theorem vk_addr (k : Nat) : L.vk k "addrBase" = L.ad k := by simp [vk, Symbolic.Env.update]
@[simp] theorem vk_pp (k : Nat) : L.vk k "ppBase" = L.pp k := by simp [vk, Symbolic.Env.update]
@[simp] theorem vk_tOff (k : Nat) : L.vk k "tOff" = L.tO k := by simp [vk, Symbolic.Env.update]
@[simp] theorem vk_cb (k : Nat) : L.vk k "cb" = L.rc k := by simp [vk, Symbolic.Env.update]
@[simp] theorem vk_exp (k : Nat) : L.vk k "expBase" = L.v "expBase" := L.vk_ne k _ (by decide)
@[simp] theorem vk_m (k : Nat) : L.vk k "m" = L.v "m" := L.vk_ne k _ (by decide)
@[simp] theorem vk_w1 (k : Nat) : L.vk k "w1" = L.v "w1" := L.vk_ne k _ (by decide)
@[simp] theorem vk_W1 (k : Nat) : L.vk k "W1" = L.v "W1" := L.vk_ne k _ (by decide)
@[simp] theorem vk_D (k : Nat) : L.vk k "D" = L.v "D" := L.vk_ne k _ (by decide)
@[simp] theorem vk_dim (k : Nat) : L.vk k "dim" = L.v "dim" := L.vk_ne k _ (by decide)

theorem stride_vk (k : Nat) : recordStride (L.vk k) = recordStride L.v := by
  simp only [recordStride, vk_w1, vk_D]

theorem width_vk (k j : Nat) : width (L.vk k) j = width L.v j := by
  simp only [width, vk_w1, vk_m]

/-- a lane's region off the exponent: its dlog rails, address register, product workspace and
record band -/
def Reg (k q : Nat) : Prop :=
  (L.dl k ≤ q ∧ q < L.dl k + 3 * L.v "D") ∨ (L.ad k ≤ q ∧ q < L.ad k + L.v "w1") ∨
    (L.pp k ≤ q ∧ q < L.pp k + 2 ^ L.v "w1") ∨
    (L.rc k ≤ q ∧ q < L.rc k + L.v "W1" * recordStride L.v)

/-- the exponent register -/
def Exp (q : Nat) : Prop := L.v "expBase" ≤ q ∧ q < L.v "expBase" + L.v "m"

end LaneSys

/-- the facts the lanes' labels read: every lane's loop-1 geometry, the lane map, and lane
regions off the exponent -/
structure LaneGeo (L : LaneSys) : Prop where
  geo : ∀ k, k < L.K → Geo (L.vk k)
  own_some : ∀ q k, L.own q = some k ↔ k < L.K ∧ L.Reg k q
  exp_off : ∀ k q, k < L.K → L.Reg k q → ¬ L.Exp q
  exp_dim : L.v "expBase" + L.v "m" ≤ L.v "dim"
  W1w : L.v "W1" * L.v "w1" < L.v "m" + L.v "w1"
  w1_pos : 0 < L.v "w1"

namespace LaneSys

variable (L : LaneSys) (tanf : Nat → Nat)

/-- lane `k`'s window label: its loop-1 label at window `jv k`, with the address register holding
window `jw`'s slice when `cp = some jw` -/
noncomputable def laneLab (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat) (cp : Option Nat)
    (k : Nat) : Nat → Bool :=
  match cp with
  | some jw => copyAct (L.vk k) jw (lab (L.vk k) tanf sp (x0 k) y (jv k))
  | none => lab (L.vk k) tanf sp (x0 k) y (jv k)

/-- the master label -/
noncomputable def mlab (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat) (cp : Option Nat)
    (q : Nat) : Bool :=
  if L.v "expBase" ≤ q ∧ q < L.v "expBase" + L.v "m" then y.testBit (q - L.v "expBase")
  else match L.own q with
    | some k => L.laneLab tanf sp x0 y jv cp k q
    | none => sp q

end LaneSys

section Labels

variable (L : LaneSys) (LG : LaneGeo L) (tanf : Nat → Nat)

/-- off lane `k`'s loop-1 region, lane `k`'s label reads its spectator word -/
theorem lab_off (k : Nat) (sp : Nat → Bool) (x0 y j q : Nat) (hr : ¬ L.Reg k q)
    (he : ¬ L.Exp q) : lab (L.vk k) tanf sp x0 y j q = sp q := by
  unfold LaneSys.Reg at hr
  unfold LaneSys.Exp at he
  apply lab_out
  show ¬ _ ∧ ¬ _ ∧ ¬ _ ∧ ¬ _ ∧ ¬ _
  simp only [LaneSys.vk_exp, LaneSys.vk_m, LaneSys.vk_dlog, LaneSys.vk_D, LaneSys.vk_addr,
    LaneSys.vk_w1, LaneSys.vk_pp, LaneSys.vk_cb, LaneSys.vk_W1, LaneSys.stride_vk]
  tauto

/-- on lane `k`'s region and on the exponent, lane `k`'s label does not read its spectator
word -/
theorem lab_on (k : Nat) (sp sp' : Nat → Bool) (x0 y j q : Nat) (hr : L.Reg k q ∨ L.Exp q) :
    lab (L.vk k) tanf sp x0 y j q = lab (L.vk k) tanf sp' x0 y j q := by
  unfold LaneSys.Reg at hr
  unfold LaneSys.Exp at hr
  unfold lab
  simp only [LaneSys.vk_exp, LaneSys.vk_m, LaneSys.vk_dlog, LaneSys.vk_D, LaneSys.vk_addr,
    LaneSys.vk_w1, LaneSys.vk_pp, LaneSys.vk_cb, LaneSys.vk_W1, LaneSys.stride_vk]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- the copy writes lane `k`'s address wires only, from the exponent -/
theorem copy_addr_reg (k j i : Nat) (hk : k < L.K) (hi : i < width (L.vk k) j) :
    L.Reg k (L.ad k + 1 * i) := by
  have := width_le (L.vk k) j
  simp only [LaneSys.vk_w1] at this
  exact Or.inr (Or.inl ⟨by omega, by omega⟩)

include LG in
theorem copy_ctrl_exp (k j i : Nat) (hk : k < L.K) (hj : j < L.v "W1")
    (hi : i < width (L.vk k) j) : L.Exp (L.v "expBase" + j * L.v "w1" + 1 * i) := by
  have := slice_bound (L.vk k) j (LG.geo k hk) (by simpa using! hj)
  simp only [LaneSys.vk_w1, LaneSys.vk_m] at this
  unfold LaneSys.Exp
  constructor <;> omega

include LG in
/-- lane `k`'s window label over any spectator word agrees with it off lane `k`'s region and
the exponent, and does not read it there -/
theorem laneLab_off (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat)
    (cp : Option Nat) (hcp : ∀ jw, cp = some jw → jw < L.v "W1") (k q : Nat) (hk : k < L.K)
    (hr : ¬ L.Reg k q) (he : ¬ L.Exp q) : L.laneLab tanf sp x0 y jv cp k q = sp q := by
  unfold LaneSys.laneLab
  cases cp with
  | none => exact lab_off L tanf k sp _ _ _ q hr he
  | some jw =>
    show copyAct (L.vk k) jw _ q = _
    unfold copyAct
    rw [cascActS_off _ _ _ _ _ _ q (fun i hi h ↦ hr (h ▸ by
      simpa using! copy_addr_reg L k jw i hk hi))]
    exact lab_off L tanf k sp _ _ _ q hr he

include LG in
theorem laneLab_on (sp sp' : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat)
    (cp : Option Nat) (hcp : ∀ jw, cp = some jw → jw < L.v "W1") (k q : Nat) (hk : k < L.K)
    (hr : L.Reg k q ∨ L.Exp q) :
    L.laneLab tanf sp x0 y jv cp k q = L.laneLab tanf sp' x0 y jv cp k q := by
  unfold LaneSys.laneLab
  cases cp with
  | none => exact lab_on L tanf k sp sp' _ _ _ q hr
  | some jw =>
    have hj := hcp jw rfl
    show copyAct (L.vk k) jw _ q = copyAct (L.vk k) jw _ q
    unfold copyAct
    by_cases ht : ∃ i, i < width (L.vk k) jw ∧ q = L.vk k "addrBase" + 1 * i
    · obtain ⟨i, hi, rfl⟩ := ht
      have hsep := copy_sep (L.vk k) (LG.geo k hk) jw (by simpa using! hj)
      rw [cascActS_at _ _ _ _ _ _ i hi hsep (copy_inj (L.vk k) jw),
        cascActS_at _ _ _ _ _ _ i hi hsep (copy_inj (L.vk k) jw),
        lab_on L tanf k sp sp' _ _ _ _ (Or.inl (by simpa using! copy_addr_reg L k jw i hk hi)),
        lab_on L tanf k sp sp' _ _ _ (L.vk k "expBase" + jw * L.vk k "w1" + 1 * i)
          (Or.inr (by simpa using! copy_ctrl_exp L LG k jw i hk hj hi))]
    · push Not at ht
      rw [cascActS_off _ _ _ _ _ _ q (fun i hi ↦ ht i hi),
        cascActS_off _ _ _ _ _ _ q (fun i hi ↦ ht i hi)]
      exact lab_on L tanf k sp sp' _ _ _ q hr

include LG in
/-- on the exponent every lane's window label reads the exponent word -/
theorem laneLab_exp (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat)
    (cp : Option Nat) (hcp : ∀ jw, cp = some jw → jw < L.v "W1") (k q : Nat) (hk : k < L.K)
    (he : L.Exp q) : L.laneLab tanf sp x0 y jv cp k q = y.testBit (q - L.v "expBase") := by
  have hr : ¬ L.Reg k q := fun h ↦ LG.exp_off k q hk h he
  unfold LaneSys.Exp at he
  have hlab : lab (L.vk k) tanf sp (x0 k) y (jv k) q = y.testBit (q - L.v "expBase") := by
    unfold lab
    simp only [LaneSys.vk_exp, LaneSys.vk_m]
    rw [ite_eq_left he]
  unfold LaneSys.laneLab
  cases cp with
  | none => exact hlab
  | some jw =>
    show copyAct (L.vk k) jw _ q = _
    unfold copyAct
    rw [cascActS_off _ _ _ _ _ _ q (fun i hi h ↦ hr (h ▸ by
      simpa using! copy_addr_reg L k jw i hk hi))]
    exact hlab

include LG in
/-- the master label is lane `k`'s window label over itself -/
theorem mlab_view (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat)
    (cp : Option Nat) (hcp : ∀ jw, cp = some jw → jw < L.v "W1") (k : Nat) (hk : k < L.K) :
    L.laneLab tanf (L.mlab tanf sp x0 y jv cp) x0 y jv cp k = L.mlab tanf sp x0 y jv cp := by
  funext q
  by_cases he : L.Exp q
  · rw [laneLab_exp L LG tanf _ x0 y jv cp hcp k q hk he]
    unfold LaneSys.mlab
    rw [ite_eq_left (show L.v "expBase" ≤ q ∧ q < L.v "expBase" + L.v "m" from he)]
  by_cases hr : L.Reg k q
  · have hown : L.own q = some k := (LG.own_some q k).mpr ⟨hk, hr⟩
    rw [laneLab_on L LG tanf _ sp x0 y jv cp hcp k q hk (Or.inl hr)]
    unfold LaneSys.mlab
    rw [ite_eq_right (show ¬ (L.v "expBase" ≤ q ∧ q < L.v "expBase" + L.v "m") from he), hown]
  · exact laneLab_off L LG tanf _ x0 y jv cp hcp k q hk hr he

include LG in
/-- lane `k`'s window label over the master label, at another window count or copy state,
is the master label with lane `k` moved -/
theorem mlab_move (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat)
    (cp : Option Nat) (hcp : ∀ jw, cp = some jw → jw < L.v "W1") (k : Nat) (hk : k < L.K)
    (j : Nat) :
    L.laneLab tanf (L.mlab tanf sp x0 y jv cp) x0 y (Function.update jv k j) cp k =
      L.mlab tanf sp x0 y (Function.update jv k j) cp := by
  funext q
  by_cases he : L.Exp q
  · rw [laneLab_exp L LG tanf _ x0 y _ cp hcp k q hk he]
    unfold LaneSys.mlab
    rw [ite_eq_left (show L.v "expBase" ≤ q ∧ q < L.v "expBase" + L.v "m" from he)]
  by_cases hr : L.Reg k q
  · have hown : L.own q = some k := (LG.own_some q k).mpr ⟨hk, hr⟩
    rw [laneLab_on L LG tanf _ sp x0 y _ cp hcp k q hk (Or.inl hr)]
    unfold LaneSys.mlab
    rw [ite_eq_right (show ¬ (L.v "expBase" ≤ q ∧ q < L.v "expBase" + L.v "m") from he), hown]
  · rw [laneLab_off L LG tanf _ x0 y _ cp hcp k q hk hr he]
    unfold LaneSys.mlab
    rw [ite_eq_right (show ¬ (L.v "expBase" ≤ q ∧ q < L.v "expBase" + L.v "m") from he), ite_eq_right (show ¬ (L.v "expBase" ≤ q ∧ q < L.v "expBase" + L.v "m") from he)]
    match h : L.own q with
    | none => rfl
    | some k' =>
      have hk' := (LG.own_some q k').mp h
      have hne : k' ≠ k := fun e ↦ hr (e ▸ hk'.2)
      unfold LaneSys.laneLab
      cases cp <;> simp only [Function.update_of_ne hne]

end Labels

end FormalRV.Audit.Gidney2025Fixed.Lanes
