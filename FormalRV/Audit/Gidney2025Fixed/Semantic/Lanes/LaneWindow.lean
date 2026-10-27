import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneCores

/-!
# One window of the window-major first loop

Window `j` of the lane program's first loop: the exponent slice is copied into a buffer register
(`bufGate`, the parsed `cxCascade` from the exponent), a fan-out copies the buffer into every
lane's address register (`fanGate`: one CNOT per buffer bit and lane, all with the buffer bit as
control), the lanes run their window cores (`LaneCores`), the fan-out clears the address
registers, and the cascade clears the buffer. Both copies are `Gate` trees: on a family they move
every label by their basis action (`gate_stage`). On the master label the buffer copy writes the
slice into the buffer word (`buf_mlab`), the fan-out turns the uncopied master label into the
copied one and back (`fan_mlab`, `fan_mlab_back`), and the second buffer copy clears it again.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareLoop1Coherent
open HoareLoop3Coherent (BrInv)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1CopyContract (width)

/-! ### A `Gate` tree as a stage -/

/-- ★ a well-typed `Gate` tree's rows on every pair of labels -/
theorem gate_rows (dim : Nat) (g : Gate) (hwt : Gate.WellTyped dim g) (B : List Nat) :
    ∀ f h, True → True →
      forgetRest dim ([] ++ B) (c_eval (gateCom dim g) (outerOf dim f h)) =
        forgetRest dim ([] ++ B) (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) h)) •
          outerOf dim (Gate.applyNat g (trunc dim f)) (Gate.applyNat g (trunc dim h))) := by
  intro f h _ _
  rw [FormalRV.QParamSpec.SeqBasisWriter.gateCom_pair dim g hwt f h, star_one, mul_one]
  congr 2
  unfold outerOf
  rw [FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _
      (fun q hq ↦ FormalRV.Arithmetic.applyNat_congr_lt dim g hwt _ _
        (fun p hp ↦ (trunc_lt f hp).symm) q hq),
    FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _
      (fun q hq ↦ FormalRV.Arithmetic.applyNat_congr_lt dim g hwt _ _
        (fun p hp ↦ (trunc_lt h hp).symm) q hq)]

/-- ★ a `Gate` tree on the wires below `fb` moves a retained family by its basis action, the
records above `fb` forgotten -/
theorem gate_stage {dim : Nat} {ι : Type} (fb : Nat) (B : List Nat) (hB : ∀ w ∈ B, w < dim)
    (hBc : ∀ w ∈ B, fb ≤ w) (g : Gate) (hwt : Gate.WellTyped dim g)
    (hfb : Gate.WellTyped fb g) (S : Finset ι) (a : ι → ℂ) (L : ι → Nat → Bool)
    (hL : ∀ x ∈ S, ∀ q, dim ≤ q → L x q = false)
    (rho : DensityMat dim) (hpos : rho.PosSemidef)
    (he : forgetRest dim B rho = forgetRest dim B (superOf dim S a L)) :
    (c_eval (gateCom dim g) rho).PosSemidef ∧
      forgetRest dim B (c_eval (gateCom dim g) rho) =
        forgetRest dim B (superOf dim S a (fun x ↦ Gate.applyNat g (L x))) := by
  have I0 := brInv_start B S a L rho hpos he
  have I1 := stage_frames (cb := fb) [] B [] (by simp) hB (by simp) (by simp) (by simp)
    (by simp) hBc S _ _ _ I0 (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) (gateCom dim g) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl)
    (Gate.applyNat g) (framesIn_of_frames (ConstAdders.Frames_of_wellTyped fb g hfb))
    (gate_rows dim g hwt B)
  rw [List.nil_append] at I1
  refine ⟨I1.pos, ?_⟩
  have hb := I1.br 0 (by simp)
  rw [keyBranch_nil] at hb
  rw [hb]
  congr 1
  refine HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun x _ ↦ mul_one _)
    (fun x hx q _ ↦ ?_)
  show Gate.applyNat g (trunc dim (L x)) q = _
  rw [trunc_of_high _ (hL x hx)]

/-! ### A CNOT family with one control -/

/-- `n` CNOTs from one control onto distinct targets -/
theorem fan1_apply (c : Nat) (t : Nat → Nat) (n : Nat) (f : Nat → Bool)
    (hct : ∀ k, k < n → t k ≠ c) (hinj : ∀ k k', k < n → k' < n → t k = t k' → k = k') :
    ∀ q, Gate.applyNat (ascGate (fun k ↦ Gate.CX c (t k)) n) f q =
      if ∃ k, k < n ∧ q = t k then xor (f q) (f c) else f q := by
  induction n with
  | zero => intro q; simp [ascGate]
  | succ n ih =>
    intro q
    have ih' := ih (fun k hk ↦ hct k (by omega)) (fun k k' hk hk' ↦ hinj k k' (by omega) (by omega))
    rw [applyNat_ascGate_succ, Gate.applyNat_CX]
    have hc : Gate.applyNat (ascGate (fun k ↦ Gate.CX c (t k)) n) f c = f c := by
      rw [ih' c, if_neg]
      rintro ⟨k, hk, he⟩
      exact hct k (by omega) he.symm
    have htn : Gate.applyNat (ascGate (fun k ↦ Gate.CX c (t k)) n) f (t n) = f (t n) := by
      rw [ih' (t n), if_neg]
      rintro ⟨k, hk, he⟩
      have := hinj n k (by omega) (by omega) he
      omega
    by_cases hq : q = t n
    · subst hq
      rw [update_eq, htn, hc, if_pos ⟨n, by omega, rfl⟩]
    · rw [update_neq _ _ _ _ hq, ih' q]
      congr 1
      apply propext
      constructor
      · rintro ⟨k, hk, he⟩; exact ⟨k, by omega, he⟩
      · rintro ⟨k, hk, he⟩
        refine ⟨k, ?_, he⟩
        by_contra h
        have : k = n := by omega
        exact hq (this ▸ he)

/-- `n` such families, family `i` from control `c + i` onto the targets `t k + i` -/
theorem fan_apply (c : Nat) (t : Nat → Nat) (K n : Nat) (f : Nat → Bool)
    (hC : ∀ k i i', k < K → i < n → i' < n → c + i' ≠ t k + i)
    (hT : ∀ k k' i i', k < K → k' < K → i < n → i' < n → t k + i = t k' + i' → k = k' ∧ i = i') :
    (∀ k i, k < K → i < n →
      Gate.applyNat (ascGate (fun i ↦ ascGate (fun k ↦ Gate.CX (c + i) (t k + i)) K) n) f (t k + i)
        = xor (f (t k + i)) (f (c + i))) ∧
    (∀ q, (∀ k i, k < K → i < n → q ≠ t k + i) →
      Gate.applyNat (ascGate (fun i ↦ ascGate (fun k ↦ Gate.CX (c + i) (t k + i)) K) n) f q
        = f q) := by
  induction n with
  | zero =>
    exact ⟨fun k i _ hi ↦ absurd hi (Nat.not_lt_zero _), fun q _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨iha, ihb⟩ := ih (fun k i i' hk hi hi' ↦ hC k i i' hk (by omega) (by omega))
      (fun k k' i i' hk hk' hi hi' ↦ hT k k' i i' hk hk' (by omega) (by omega))
    set A := Gate.applyNat (ascGate (fun i ↦ ascGate (fun k ↦ Gate.CX (c + i) (t k + i)) K) n) f
      with hA
    have hstep := fan1_apply (c + n) (fun k ↦ t k + n) K A
      (fun k hk ↦ (hC k n n hk (by omega) (by omega)).symm)
      (fun k k' hk hk' he ↦ (hT k k' n n hk hk' (by omega) (by omega) he).1)
    have hAc : A (c + n) = f (c + n) :=
      ihb _ (fun k i hk hi ↦ hC k i n hk (by omega) (by omega))
    have hAt (k : Nat) (hk : k < K) : A (t k + n) = f (t k + n) :=
      ihb _ (fun k' i hk' hi he ↦ by
        have := hT k k' n i hk hk' (by omega) (by omega) he
        omega)
    refine ⟨fun k i hk hi ↦ ?_, fun q hq ↦ ?_⟩
    · rw [applyNat_ascGate_succ, hstep]
      by_cases hin : i = n
      · subst hin
        rw [if_pos ⟨k, hk, rfl⟩, hAt k hk, hAc]
      · rw [if_neg]
        · exact iha k i hk (by omega)
        · rintro ⟨k', hk', he⟩
          have := hT k k' i n hk hk' hi (by omega) he
          omega
    · rw [applyNat_ascGate_succ, hstep, if_neg]
      · exact ihb q (fun k i hk hi ↦ hq k i hk (by omega))
      · rintro ⟨k, hk, he⟩
        exact hq k n hk (by omega) he

/-! ### The window's copies on the master label -/

namespace LaneSys

variable (L : LaneSys)

/-- the buffer copy: the exponent slice of window `j` onto the buffer register -/
def bufGate (buf j : Nat) : Gate :=
  ascGate (cascGateS (L.v "expBase" + j * L.v "w1") 1 buf 1) (width L.v j)

/-- the fan-out: each buffer bit onto that bit of every lane's address register -/
def fanGate (buf j : Nat) : Gate :=
  ascGate (fun i ↦ ascGate (fun k ↦ Gate.CX (buf + i) (L.ad k + i)) L.K) (width L.v j)

/-- the spectator word with window `j`'s slice of `y` added onto the buffer register -/
def bufSet (buf j y : Nat) (sp : Nat → Bool) : Nat → Bool := fun q ↦
  if buf ≤ q ∧ q < buf + width L.v j then xor (sp q) (y.testBit (j * L.v "w1" + (q - buf)))
  else sp q

theorem bufSet_bufSet (buf j y : Nat) (sp : Nat → Bool) :
    L.bufSet buf j y (L.bufSet buf j y sp) = sp := by
  funext q
  unfold bufSet
  split_ifs with h
  · cases sp q <;> cases y.testBit (j * L.v "w1" + (q - buf)) <;> rfl
  · rfl

end LaneSys

/-- the buffer: off the exponent and every lane's region, below the copies' frame bound -/
structure BufGeo (L : LaneSys) (buf fb : Nat) : Prop where
  off_exp : ∀ i, i < L.v "w1" → ¬ L.Exp (buf + i)
  off_lanes : ∀ i, i < L.v "w1" → L.own (buf + i) = none
  below : buf + L.v "w1" ≤ fb

section Copies

variable (L : LaneSys) (LG : LaneGeo L) (tanf : Nat → Nat) (buf fb : Nat) (BG : BufGeo L buf fb)

include LG in
/-- window `j`'s slice lies in the exponent register -/
theorem slice_fit (j : Nat) (hj : j < L.v "W1") : j * L.v "w1" + width L.v j ≤ L.v "m" := by
  have := LG.W1w
  have hmul : (j + 1) * L.v "w1" ≤ L.v "W1" * L.v "w1" := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hmul
  unfold width
  have := Nat.min_le_right (L.v "w1") (L.v "m" - j * L.v "w1")
  omega

include LG in
/-- every lane's address register is in its region -/
theorem addr_reg (k i : Nat) (hk : k < L.K) (hi : i < L.v "w1") : L.Reg k (L.ad k + i) :=
  Or.inr (Or.inl ⟨by omega, by omega⟩)

include LG in
theorem addr_inj (k k' i i' : Nat) (hk : k < L.K) (hk' : k' < L.K) (hi : i < L.v "w1")
    (hi' : i' < L.v "w1") (he : L.ad k + i = L.ad k' + i') : k = k' ∧ i = i' := by
  have h1 := (LG.own_some _ k).mpr ⟨hk, addr_reg L LG k i hk hi⟩
  have h2 := (LG.own_some _ k').mpr ⟨hk', addr_reg L LG k' i' hk' hi'⟩
  rw [he, h2] at h1
  have := (Option.some.inj h1).symm
  subst this
  exact ⟨rfl, by omega⟩

include LG BG in
/-- the master label reads the spectator word on the buffer -/
theorem mlab_buf (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat)
    (cp : Option Nat) (i : Nat) (hi : i < L.v "w1") :
    L.mlab tanf sp x0 y jv cp (buf + i) = sp (buf + i) := by
  unfold LaneSys.mlab
  rw [if_neg (show ¬ (L.v "expBase" ≤ buf + i ∧ buf + i < L.v "expBase" + L.v "m") from
    BG.off_exp i hi), BG.off_lanes i hi]

include LG BG in
/-- the master label reads the spectator word only off the exponent and the lanes: two
spectator words that agree there give one master label -/
theorem mlab_sp_congr (sp sp' : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat)
    (cp : Option Nat) (hcp : ∀ jw, cp = some jw → jw < L.v "W1") (q : Nat)
    (h : ¬ L.Exp q → L.own q = none → sp q = sp' q) :
    L.mlab tanf sp x0 y jv cp q = L.mlab tanf sp' x0 y jv cp q := by
  unfold LaneSys.mlab
  by_cases he : L.v "expBase" ≤ q ∧ q < L.v "expBase" + L.v "m"
  · rw [if_pos he, if_pos he]
  · rw [if_neg he, if_neg he]
    match ho : L.own q with
    | none => exact h he ho
    | some k =>
      obtain ⟨hk, hr⟩ := (LG.own_some q k).mp ho
      exact laneLab_on L LG tanf sp sp' x0 y jv cp hcp k q hk (Or.inl hr)

include LG BG in
/-- ★ the buffer copy writes window `j`'s slice into the buffer word -/
theorem buf_mlab (j : Nat) (hj : j < L.v "W1") (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat)
    (jv : Nat → Nat) (cp : Option Nat) (hcp : ∀ jw, cp = some jw → jw < L.v "W1") :
    Gate.applyNat (L.bufGate buf j) (L.mlab tanf sp x0 y jv cp) =
      L.mlab tanf (L.bufSet buf j y sp) x0 y jv cp := by
  have hw := width_le L.v j
  have hsl : j * L.v "w1" + width L.v j ≤ L.v "m" := slice_fit L LG j hj
  have hctrl (i : Nat) (hi : i < width L.v j) : L.Exp (L.v "expBase" + j * L.v "w1" + 1 * i) := by
    unfold LaneSys.Exp; constructor <;> omega
  have hsep : ∀ i k, i < width L.v j → k < width L.v j →
      L.v "expBase" + j * L.v "w1" + 1 * i ≠ buf + 1 * k := fun i k hi hk he ↦
    BG.off_exp k (by omega) (by
      have e : buf + k = L.v "expBase" + j * L.v "w1" + 1 * i := by omega
      rw [e]; exact hctrl i hi)
  have hinj : ∀ i k, i < width L.v j → k < width L.v j → i ≠ k → buf + 1 * i ≠ buf + 1 * k :=
    fun i k _ _ h he ↦ h (by omega)
  funext q
  show cascActS _ _ _ _ _ _ q = _
  by_cases ht : ∃ i, i < width L.v j ∧ q = buf + 1 * i
  · obtain ⟨i, hi, rfl⟩ := ht
    rw [cascActS_at _ _ _ _ _ _ i hi hsep hinj, show buf + 1 * i = buf + i by ring,
      mlab_buf L LG tanf buf fb BG _ x0 y jv cp i (by omega),
      mlab_buf L LG tanf buf fb BG _ x0 y jv cp i (by omega)]
    unfold LaneSys.mlab
    rw [if_pos (show L.v "expBase" ≤ L.v "expBase" + j * L.v "w1" + 1 * i ∧
      L.v "expBase" + j * L.v "w1" + 1 * i < L.v "expBase" + L.v "m" by constructor <;> omega)]
    unfold LaneSys.bufSet
    rw [if_pos ⟨by omega, by omega⟩]
    congr 2
    omega
  · push Not at ht
    rw [cascActS_off _ _ _ _ _ _ q (fun i hi ↦ ht i hi)]
    refine mlab_sp_congr L LG tanf buf fb BG _ _ x0 y jv cp hcp q (fun _ _ ↦ ?_)
    unfold LaneSys.bufSet
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact ht (q - buf) (by omega) (by omega)

include LG BG in
/-- ★ the fan-out copies the buffer word into every lane's address register: with window `j`'s
slice in the buffer, the uncopied master label becomes the copied one -/
theorem fan_mlab (j : Nat) (hj : j < L.v "W1") (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat)
    (jv : Nat → Nat) (hb : ∀ i, i < width L.v j → sp (buf + i) = y.testBit (j * L.v "w1" + i)) :
    Gate.applyNat (L.fanGate buf j) (L.mlab tanf sp x0 y jv none) =
      L.mlab tanf sp x0 y jv (some j) := by
  have hw := width_le L.v j
  have hcp0 : ∀ jw, (none : Option Nat) = some jw → jw < L.v "W1" := fun _ h ↦ by cases h
  have hcp1 : ∀ jw, (some j : Option Nat) = some jw → jw < L.v "W1" := fun jw h ↦
    (Option.some.inj h) ▸ hj
  obtain ⟨ha, hb'⟩ := fan_apply buf L.ad L.K (width L.v j) (L.mlab tanf sp x0 y jv none)
    (fun k i i' hk hi hi' he ↦ by
      have h1 := BG.off_lanes i' (by omega)
      rw [he, (LG.own_some _ k).mpr ⟨hk, addr_reg L LG k i hk (by omega)⟩] at h1
      exact absurd h1 (by simp))
    (fun k k' i i' hk hk' hi hi' he ↦ addr_inj L LG k k' i i' hk hk' (by omega) (by omega) he)
  funext q
  unfold LaneSys.fanGate
  by_cases ht : ∃ k i, k < L.K ∧ i < width L.v j ∧ q = L.ad k + i
  · obtain ⟨k, i, hk, hi, rfl⟩ := ht
    rw [ha k i hk hi, mlab_buf L LG tanf buf fb BG _ x0 y jv none i (by omega), hb i hi]
    have G := LG.geo k hk
    have hsl := slice_fit L LG j hj
    have hown := (LG.own_some _ k).mpr ⟨hk, addr_reg L LG k i hk (by omega)⟩
    have hne : ¬ (L.v "expBase" ≤ L.ad k + i ∧ L.ad k + i < L.v "expBase" + L.v "m") :=
      LG.exp_off k _ hk (addr_reg L LG k i hk (by omega))
    have hsep := copy_sep (L.vk k) G j (by simpa using hj)
    have e1 : lab (L.vk k) tanf sp (x0 k) y (jv k) (L.ad k + i) = false := by
      have := lab_addr (L.vk k) tanf sp (x0 k) y (jv k) G i (by simpa using (show i < L.v "w1" by omega))
      simpa using this
    have e2 : lab (L.vk k) tanf sp (x0 k) y (jv k) (L.v "expBase" + j * L.v "w1" + 1 * i) =
        y.testBit (j * L.v "w1" + i) := by
      have := lab_exp (L.vk k) tanf sp (x0 k) y (jv k) (j * L.v "w1" + i)
        (by simpa using (show j * L.v "w1" + i < L.v "m" by omega))
      simp only [LaneSys.vk_exp] at this
      rw [show L.v "expBase" + j * L.v "w1" + 1 * i = L.v "expBase" + (j * L.v "w1" + i) by ring]
      exact this
    have e3 (Fl : Nat → Bool) : copyAct (L.vk k) j Fl (L.ad k + i) =
        xor (Fl (L.ad k + i)) (Fl (L.v "expBase" + j * L.v "w1" + 1 * i)) := by
      unfold copyAct
      have := cascActS_at (L.vk k "expBase" + j * L.vk k "w1") 1 (L.vk k "addrBase") 1 Fl
        (width (L.vk k) j) i (by simpa [LaneSys.width_vk] using hi) hsep (copy_inj (L.vk k) j)
      simpa [LaneSys.width_vk] using this
    unfold LaneSys.mlab
    rw [if_neg hne, if_neg hne, hown]
    simp only [LaneSys.laneLab]
    rw [e3, e1, e2]
  · push Not at ht
    rw [hb' q (fun k i hk hi ↦ ht k i hk hi)]
    unfold LaneSys.mlab
    split_ifs with he
    · rfl
    · match ho : L.own q with
      | none => rfl
      | some k =>
        obtain ⟨hk, hr⟩ := (LG.own_some q k).mp ho
        simp only [LaneSys.laneLab]
        unfold copyAct
        rw [cascActS_off _ _ _ _ _ _ q (fun i hi h ↦ ht k i hk
          (by simpa [LaneSys.width_vk] using hi) (by simpa using h))]

include LG BG in
/-- ★ the second fan-out clears every lane's address register again -/
theorem fan_mlab_back (j : Nat) (hj : j < L.v "W1") (sp : Nat → Bool) (x0 : Nat → Nat)
    (y : Nat) (jv : Nat → Nat)
    (hb : ∀ i, i < width L.v j → sp (buf + i) = y.testBit (j * L.v "w1" + i)) :
    Gate.applyNat (L.fanGate buf j) (L.mlab tanf sp x0 y jv (some j)) =
      L.mlab tanf sp x0 y jv none := by
  have hw := width_le L.v j
  have hcp1 : ∀ jw, (some j : Option Nat) = some jw → jw < L.v "W1" := fun jw h ↦
    (Option.some.inj h) ▸ hj
  have hcopied := fan_mlab L LG tanf buf fb BG j hj sp x0 y jv hb
  obtain ⟨ha, hb'⟩ := fan_apply buf L.ad L.K (width L.v j) (L.mlab tanf sp x0 y jv (some j))
    (fun k i i' hk hi hi' he ↦ by
      have h1 := BG.off_lanes i' (by omega)
      rw [he, (LG.own_some _ k).mpr ⟨hk, addr_reg L LG k i hk (by omega)⟩] at h1
      exact absurd h1 (by simp))
    (fun k k' i i' hk hk' hi hi' he ↦ addr_inj L LG k k' i i' hk hk' (by omega) (by omega) he)
  obtain ⟨ha0, hb0⟩ := fan_apply buf L.ad L.K (width L.v j) (L.mlab tanf sp x0 y jv none)
    (fun k i i' hk hi hi' he ↦ by
      have h1 := BG.off_lanes i' (by omega)
      rw [he, (LG.own_some _ k).mpr ⟨hk, addr_reg L LG k i hk (by omega)⟩] at h1
      exact absurd h1 (by simp))
    (fun k k' i i' hk hk' hi hi' he ↦ addr_inj L LG k k' i i' hk hk' (by omega) (by omega) he)
  funext q
  unfold LaneSys.fanGate at hcopied ⊢
  by_cases ht : ∃ k i, k < L.K ∧ i < width L.v j ∧ q = L.ad k + i
  · obtain ⟨k, i, hk, hi, rfl⟩ := ht
    -- the copied label's address bit is the uncopied one's plus the buffer bit
    have e := congrFun hcopied (L.ad k + i)
    rw [ha0 k i hk hi] at e
    rw [ha k i hk hi, ← e, mlab_buf L LG tanf buf fb BG _ x0 y jv (some j) i (by omega),
      mlab_buf L LG tanf buf fb BG _ x0 y jv none i (by omega)]
    generalize L.mlab tanf sp x0 y jv none (L.ad k + i) = a
    generalize sp (buf + i) = b
    cases a <;> cases b <;> rfl
  · push Not at ht
    rw [hb' q (fun k i hk hi ↦ ht k i hk hi), ← congrFun hcopied q,
      hb0 q (fun k i hk hi ↦ ht k i hk hi)]

end Copies

/-! ### The window -/

namespace LaneSys

variable (L : LaneSys)

/-- window `j`: the buffer copy, the fan-out, the lanes' cores, the fan-out, the buffer copy -/
noncomputable def winCmd (buf j : Nat) (aenv : ArrEnv) : BaseCom (L.v "dim") :=
  .useq (gateCom (L.v "dim") (L.bufGate buf j))
    (.useq (gateCom (L.v "dim") (L.fanGate buf j))
      (.useq (L.laneCores j aenv L.K)
        (.useq (gateCom (L.v "dim") (L.fanGate buf j)) (gateCom (L.v "dim") (L.bufGate buf j)))))

theorem winCmd_eval (buf j : Nat) (aenv : ArrEnv) (ρ : DensityMat (L.v "dim")) :
    c_eval (L.winCmd buf j aenv) ρ =
      c_eval (gateCom (L.v "dim") (L.bufGate buf j)) (c_eval (gateCom (L.v "dim") (L.fanGate buf j))
        (c_eval (L.laneCores j aenv L.K) (c_eval (gateCom (L.v "dim") (L.fanGate buf j))
          (c_eval (gateCom (L.v "dim") (L.bufGate buf j)) ρ)))) := by
  simp only [winCmd, c_eval_useq]

end LaneSys

section Window

variable (L : LaneSys) (LG : LaneGeo L) (buf fb : Nat) (BG : BufGeo L buf fb)
  (hexp : L.v "expBase" + L.v "m" ≤ fb) (hfbd : fb ≤ L.v "dim")

include LG BG hexp hfbd in
/-- the buffer copy is a well-typed tree below any bound from the frame bound up -/
theorem bufGate_wt (j : Nat) (hj : j < L.v "W1") (d : Nat) (hd : fb ≤ d) :
    Gate.WellTyped d (L.bufGate buf j) := by
  have hsl := slice_fit L LG j hj
  have hw := width_le L.v j
  have hb := BG.below
  have hm := LG.exp_dim
  have hw1 := LG.w1_pos
  refine cascGateS_ascGate_wellTyped d _ _ _ _ _ (by omega) (fun i hi ↦ by omega)
    (fun i hi ↦ by omega) (fun i hi he ↦ BG.off_exp i (by omega) ?_)
  have e : buf + i = L.v "expBase" + (j * L.v "w1" + i) := by omega
  rw [e]; unfold LaneSys.Exp; constructor <;> omega

include LG BG hexp hfbd in
theorem fanGate_wt (j : Nat) (d : Nat) (hd : fb ≤ d)
    (hfb : ∀ k, k < L.K → L.pp k + 2 ^ L.v "w1" ≤ fb) : Gate.WellTyped d (L.fanGate buf j) := by
  have hw := width_le L.v j
  have hb := BG.below
  have hm := LG.exp_dim
  have hw1 := LG.w1_pos
  have hp2 := Nat.two_pow_pos (L.v "w1")
  refine ascGate_wellTyped _ (by omega) _ (fun i hi ↦ ascGate_wellTyped _ (by omega) _
    (fun k hk ↦ ⟨by omega, ?_, fun he ↦ ?_⟩))
  · have G := LG.geo k hk
    have := G.addr_pp; have := hfb k hk
    simp only [LaneSys.vk_addr, LaneSys.vk_pp, LaneSys.vk_w1] at *
    omega
  · have h1 := BG.off_lanes i (by omega)
    rw [he, (LG.own_some _ k).mpr ⟨hk, addr_reg L LG k i hk (by omega)⟩] at h1
    exact absurd h1 (by simp)

variable (F : Nat) (c : Ctx) (hv : ∀ s, c.lookupVar s = (L.v s : ℂ)) (aenv : ArrEnv)
  (hfb : ∀ k, k < L.K → L.pp k + 2 ^ L.v "w1" ≤ fb)
  (hfbc : ∀ k, k < L.K → fb ≤ L.rc k)

include LG BG hexp hfbd F hv hfb hfbc in
/-- ★★ window `j` of the window-major first loop: every lane moves from window `j` to `j + 1`,
the lanes' window-`j` records forgotten, the buffer clean again -/
theorem lane_window (j : Nat) (hj : j < L.v "W1") (B : List Nat)
    (hB : ∀ w ∈ B, w < L.v "dim" ∧ fb ≤ w ∧
      ∀ k, k < L.K → (w < L.rc k ∨ L.rc k + L.v "W1" * recordStride L.v ≤ w))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (sp : ι → Nat → Bool) (x0 : ι → Nat → Nat)
    (y : ι → Nat) (hsp : ∀ x ∈ S, ∀ q, L.v "dim" ≤ q → sp x q = false)
    (hbuf : ∀ x ∈ S, ∀ i, i < L.v "w1" → sp x (buf + i) = false)
    (rho : DensityMat (L.v "dim")) (hpos : rho.PosSemidef)
    (he : forgetRest (L.v "dim") (B ++ L.lrecs j 0) rho =
      forgetRest (L.v "dim") (B ++ L.lrecs j 0) (superOf (L.v "dim") S a
        (fun x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (jvAt j 0) none))) :
    (c_eval (L.winCmd buf j aenv) rho).PosSemidef ∧
      forgetRest (L.v "dim") (B ++ L.lrecs j L.K) (c_eval (L.winCmd buf j aenv) rho) =
        forgetRest (L.v "dim") (B ++ L.lrecs j L.K) (superOf (L.v "dim") S a
          (fun x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (jvAt j L.K) none)) := by
  set tanf := arrAt aenv "Tanf" with htanf
  have hw := width_le L.v j
  have hcp0 : ∀ jw, (none : Option Nat) = some jw → jw < L.v "W1" := fun _ h ↦ by cases h
  have hcp1 : ∀ jw, (some j : Option Nat) = some jw → jw < L.v "W1" := fun jw h ↦
    (Option.some.inj h) ▸ hj
  -- the forgotten records: below the top, above the frame bound
  have hR (n : Nat) : ∀ w ∈ B ++ L.lrecs j n, w < L.v "dim" ∧ fb ≤ w := by
    intro w hw'
    rcases List.mem_append.mp hw' with h | h
    · exact ⟨(hB w h).1, (hB w h).2.1⟩
    · obtain ⟨k, hkm, hwk⟩ := List.mem_flatMap.mp h
      have hk := List.mem_range.mp hkm
      have hb := lrec_band L LG j hj n k w hwk hk
      have := rec_dim L LG k hk
      have := hfbc k hk
      exact ⟨by omega, by omega⟩
  have hbw := bufGate_wt L LG buf fb BG hexp hfbd j hj
  have hfw := fanGate_wt L LG buf fb BG hexp hfbd j
  -- the spectator word with the slice in the buffer
  set sp1 : ι → Nat → Bool := fun x ↦ L.bufSet buf j (y x) (sp x) with hsp1
  have hsp1d : ∀ x ∈ S, ∀ q, L.v "dim" ≤ q → sp1 x q = false := by
    intro x hx q hq
    have hb := BG.below
    show L.bufSet buf j (y x) (sp x) q = false
    unfold LaneSys.bufSet
    rw [if_neg (by omega)]
    exact hsp x hx q hq
  have hslice : ∀ x ∈ S, ∀ i, i < width L.v j → sp1 x (buf + i) = (y x).testBit (j * L.v "w1" + i) := by
    intro x hx i hi
    show L.bufSet buf j (y x) (sp x) (buf + i) = _
    unfold LaneSys.bufSet
    rw [if_pos ⟨by omega, by omega⟩, hbuf x hx i (by omega), Bool.false_xor]
    congr 2; omega
  -- 1. the buffer copy
  obtain ⟨p1, e1⟩ := gate_stage fb _ (fun w h ↦ (hR 0 w h).1) (fun w h ↦ (hR 0 w h).2) _
    (hbw _ hfbd) (hbw _ le_rfl) S a _
    (fun x hx ↦ mlab_high L LG tanf (sp x) (x0 x) (y x) (jvAt j 0) none (hsp x hx)) rho hpos he
  simp only [buf_mlab L LG tanf buf fb BG j hj _ _ _ _ none hcp0] at e1
  -- 2. the fan-out
  obtain ⟨p2, e2⟩ := gate_stage fb _ (fun w h ↦ (hR 0 w h).1) (fun w h ↦ (hR 0 w h).2) _
    (hfw _ hfbd hfb) (hfw _ le_rfl hfb) S a _
    (fun x hx ↦ mlab_high L LG tanf (sp1 x) (x0 x) (y x) (jvAt j 0) none (hsp1d x hx)) _ p1 e1
  have e2' : forgetRest (L.v "dim") (B ++ L.lrecs j 0) (c_eval (gateCom (L.v "dim")
      (L.fanGate buf j)) (c_eval (gateCom (L.v "dim") (L.bufGate buf j)) rho)) =
      forgetRest (L.v "dim") (B ++ L.lrecs j 0) (superOf (L.v "dim") S a
        (fun x ↦ L.mlab tanf (sp1 x) (x0 x) (y x) (jvAt j 0) (some j))) := by
    rw [e2]
    congr 1
    refine HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun x _ ↦ rfl) (fun x hx q _ ↦ ?_)
    rw [fan_mlab L LG tanf buf fb BG j hj (sp1 x) (x0 x) (y x) (jvAt j 0) (hslice x hx)]
  -- 3. the lanes' cores
  obtain ⟨p3, e3⟩ := lane_cores L LG F c hv aenv fb hfb hfbc j hj B hB S a sp1 x0 y hsp1d _ p2 e2'
    L.K le_rfl
  -- 4. the fan-out back
  obtain ⟨p4, e4⟩ := gate_stage fb _ (fun w h ↦ (hR L.K w h).1) (fun w h ↦ (hR L.K w h).2) _
    (hfw _ hfbd hfb) (hfw _ le_rfl hfb) S a _
    (fun x hx ↦ mlab_high L LG tanf (sp1 x) (x0 x) (y x) (jvAt j L.K) (some j) (hsp1d x hx)) _ p3 e3
  have e4' : forgetRest (L.v "dim") (B ++ L.lrecs j L.K) (c_eval (gateCom (L.v "dim")
      (L.fanGate buf j)) (c_eval (L.laneCores j aenv L.K) (c_eval (gateCom (L.v "dim")
        (L.fanGate buf j)) (c_eval (gateCom (L.v "dim") (L.bufGate buf j)) rho)))) =
      forgetRest (L.v "dim") (B ++ L.lrecs j L.K) (superOf (L.v "dim") S a
        (fun x ↦ L.mlab tanf (sp1 x) (x0 x) (y x) (jvAt j L.K) none)) := by
    rw [e4]
    congr 1
    refine HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun x _ ↦ rfl) (fun x hx q _ ↦ ?_)
    rw [fan_mlab_back L LG tanf buf fb BG j hj (sp1 x) (x0 x) (y x) (jvAt j L.K) (hslice x hx)]
  -- 5. the buffer copy back
  obtain ⟨p5, e5⟩ := gate_stage fb _ (fun w h ↦ (hR L.K w h).1) (fun w h ↦ (hR L.K w h).2) _
    (hbw _ hfbd) (hbw _ le_rfl) S a _
    (fun x hx ↦ mlab_high L LG tanf (sp1 x) (x0 x) (y x) (jvAt j L.K) none (hsp1d x hx)) _ p4 e4'
  rw [L.winCmd_eval]
  refine ⟨p5, ?_⟩
  rw [e5]
  congr 1
  refine HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun x _ ↦ rfl) (fun x hx q _ ↦ ?_)
  rw [buf_mlab L LG tanf buf fb BG j hj (sp1 x) (x0 x) (y x) (jvAt j L.K) none hcp0]
  show L.mlab tanf (L.bufSet buf j (y x) (L.bufSet buf j (y x) (sp x))) (x0 x) (y x) (jvAt j L.K)
    none q = _
  rw [L.bufSet_bufSet]

include LG in
/-- the master label reads the window counts only of the lanes there are -/
theorem mlab_jv_congr (tanf : Nat → Nat) (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat)
    (jv jv' : Nat → Nat) (cp : Option Nat) (h : ∀ k, k < L.K → jv k = jv' k) :
    L.mlab tanf sp x0 y jv cp = L.mlab tanf sp x0 y jv' cp := by
  funext q
  unfold LaneSys.mlab
  split_ifs
  · rfl
  · rcases ho : L.own q with _ | k
    · rfl
    · have hk := ((LG.own_some q k).mp ho).1
      simp only [LaneSys.laneLab, h k hk]

theorem lrecs_next (j : Nat) : L.lrecs j L.K = L.lrecs (j + 1) 0 := by
  unfold LaneSys.lrecs
  refine List.flatMap_congr (fun k hk ↦ ?_)
  have := List.mem_range.mp hk
  simp only [jvAt, if_pos this, Nat.not_lt_zero, if_false]

/-- the first `n` windows -/
noncomputable def LaneSys.tripCmd (buf : Nat) (aenv : ArrEnv) (n : Nat) : BaseCom (L.v "dim") :=
  (List.range n).foldl (fun C j ↦ .useq C (L.winCmd buf j aenv)) .cskip

theorem LaneSys.tripCmd_succ (buf : Nat) (aenv : ArrEnv) (n : Nat) (ρ : DensityMat (L.v "dim")) :
    c_eval (L.tripCmd buf aenv (n + 1)) ρ =
      c_eval (L.winCmd buf n aenv) (c_eval (L.tripCmd buf aenv n) ρ) := by
  simp only [LaneSys.tripCmd, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    c_eval_useq]

include LG BG hexp hfbd F hv hfb hfbc in
/-- ★★★ the window-major first loop: every lane runs all `W1` windows, every lane's loop-1
records forgotten, the buffer clean -/
theorem lane_trip (B : List Nat)
    (hB : ∀ w ∈ B, w < L.v "dim" ∧ fb ≤ w ∧
      ∀ k, k < L.K → (w < L.rc k ∨ L.rc k + L.v "W1" * recordStride L.v ≤ w))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (sp : ι → Nat → Bool) (x0 : ι → Nat → Nat)
    (y : ι → Nat) (hsp : ∀ x ∈ S, ∀ q, L.v "dim" ≤ q → sp x q = false)
    (hbuf : ∀ x ∈ S, ∀ i, i < L.v "w1" → sp x (buf + i) = false)
    (rho : DensityMat (L.v "dim")) (hpos : rho.PosSemidef)
    (he : forgetRest (L.v "dim") B rho = forgetRest (L.v "dim") B (superOf (L.v "dim") S a
        (fun x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (fun _ ↦ 0) none))) :
    ∀ n, n ≤ L.v "W1" → (c_eval (L.tripCmd buf aenv n) rho).PosSemidef ∧
      forgetRest (L.v "dim") (B ++ L.lrecs n 0) (c_eval (L.tripCmd buf aenv n) rho) =
        forgetRest (L.v "dim") (B ++ L.lrecs n 0) (superOf (L.v "dim") S a
          (fun x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (fun _ ↦ n) none))
  | 0, _ => by
    have h0 : L.lrecs 0 0 = [] := by
      unfold LaneSys.lrecs
      simp [allRecs, jvAt]
    refine ⟨hpos, ?_⟩
    rw [h0, List.append_nil]
    exact he
  | n + 1, hn => by
    obtain ⟨hp, he'⟩ := lane_trip B hB S a sp x0 y hsp hbuf rho hpos he n (by omega)
    have hjv : (fun _ ↦ n) = jvAt n 0 := by funext k; simp [jvAt]
    rw [hjv] at he'
    obtain ⟨h1, h2⟩ := lane_window L LG buf fb BG hexp hfbd F c hv aenv hfb hfbc n (by omega) B hB
      S a sp x0 y hsp hbuf _ hp he'
    rw [LaneSys.tripCmd_succ]
    refine ⟨h1, ?_⟩
    rw [← lrecs_next L n, h2]
    congr 1
    refine HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun x _ ↦ rfl) (fun x _ q _ ↦ ?_)
    rw [mlab_jv_congr L LG _ _ _ _ (jvAt n L.K) (fun _ ↦ n + 1) none
      (fun k hk ↦ by simp [jvAt, hk])]

end Window

#verify_clean lane_window
#verify_clean lane_trip

end FormalRV.Audit.Gidney2025Fixed.Lanes
