import FormalRV.Audit.Zhou2025.Semantic.Driver.MulFrame

/-!
# One window of the recycled driver, on its branch family

Helpers for `window_step` (below): the Hadamard band avoids every other wire (`hBandCom_avoids`),
the driver's words are admitted by the multiplication (`zhWord_cells`), and the readout's labels
on a driver word read the right guards, fresh records and data bits (`read_fresh`, `read_guard`,
`read_data`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Zhou2025.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (ComAvoids zeroBandCells)
open FormalRV.QParam.Ex1 (hBandCom)
open GEWordContract (setRegN testBit_setRegN Cells)
open FormalRV.Audit.Shared.Semiclassical (windowOut windowOut_contig)

/-- The Hadamard band avoids every wire outside it. -/
theorem hBandCom_avoids (dim base w : Nat) :
    ∀ n, (w < base ∨ base + n ≤ w) → ComAvoids w (hBandCom dim base n)
  | 0, _ => ComAvoids.cskip
  | n + 1, h => ComAvoids.useq (hBandCom_avoids dim base w n (by omega))
      (ComAvoids.embedU _ (show w ≠ base + n by omega))

section Labels

variable {pb wb xw wE ctrl PL R0 nE : Nat}

/-- ★ **The driver's words are admitted by the multiplication of any window.** -/
theorem zhWord_cells {P L ob az nZ cb nR : Nat} (hPL : PL = P * L)
    (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob) (hoz : ob + P * (L + 1) ≤ az)
    (hzx : az + nZ ≤ xw) (hxc : xw + wE ≤ ctrl) (hcc : ctrl < cb) (hcR : cb + nR ≤ R0)
    (regs : Nat × Nat) (a r : Nat) :
    Cells (mulCells P L pb wb ob az nZ ctrl cb nR) (zhWord pb wb xw wE ctrl PL R0 nE regs a r) := by
  subst hPL
  have hPL1 : P * (L + 1) = P * L + P := by ring
  rw [mulCells_iff]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩ <;>
    rw [zhWord_bit] <;> split_ifs <;> first | rfl | omega

/-- After `i` stages of the readout, the record of stage `i` is still clear. -/
theorem read_fresh (regs : Nat × Nat) (n p a r b i : Nat) (hi : i < n) (hn : n ≤ wE) (hr : r < 2 ^ p)
    (hpn : p + n ≤ nE) (hxc : xw + wE ≤ ctrl) (hcR : ctrl < R0) :
    windowOut (fun j ↦ xw + j) (fun j ↦ R0 + p + j) i b
      (zhWord pb wb xw wE ctrl PL R0 nE regs a r).testBit (R0 + p + i) = false := by
  rw [windowOut_contig xw (R0 + p) b _ i (Or.inl (by omega))]
  have c1 : ¬ (xw ≤ R0 + p + i ∧ R0 + p + i < xw + i) := by omega
  have c2 : ¬ (R0 + p ≤ R0 + p + i ∧ R0 + p + i < R0 + p + i) := by omega
  have c3 : R0 ≤ R0 + p + i ∧ R0 + p + i < R0 + nE := ⟨by omega, by omega⟩
  simp only [if_neg c1, if_neg c2, zhWord_bit, if_pos c3, show R0 + p + i - R0 = p + i by omega]
  exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num)
    (by omega)))

/-- After `i` stages, a record below stage `i`'s, inside the readout's records, reads the
outcome word `r + 2^p·b`. -/
theorem read_guard (regs : Nat × Nat) (n p a r b i j : Nat) (hi : i < n) (hn : n ≤ wE)
    (hr : r < 2 ^ p) (hpn : p + n ≤ nE) (hxc : xw + wE ≤ ctrl) (hcR : ctrl < R0) (hj : j < p + i) :
    windowOut (fun j ↦ xw + j) (fun j ↦ R0 + p + j) i b
      (zhWord pb wb xw wE ctrl PL R0 nE regs a r).testBit (R0 + j) = (r + 2 ^ p * b).testBit j := by
  rw [windowOut_contig xw (R0 + p) b _ i (Or.inl (by omega)),
    FormalRV.QParamSpec.CorpusShor.QftInv.tb_band r b p j hr]
  have c1 : ¬ (xw ≤ R0 + j ∧ R0 + j < xw + i) := by omega
  by_cases hjp : p ≤ j
  · have c2 : R0 + p ≤ R0 + j ∧ R0 + j < R0 + p + i := ⟨by omega, by omega⟩
    have c3 : ¬ (j < p) := by omega
    simp only [if_neg c1, if_pos c2, if_neg c3, show R0 + j - (R0 + p) = j - p by omega]
  · have c2 : ¬ (R0 + p ≤ R0 + j ∧ R0 + j < R0 + p + i) := by omega
    have c3 : j < p := by omega
    have c4 : R0 ≤ R0 + j ∧ R0 + j < R0 + nE := ⟨by omega, by omega⟩
    simp only [if_neg c1, if_neg c2, if_pos c3, zhWord_bit, if_pos c4, Nat.add_sub_cancel_left]

/-- After `i` stages, the data bit of stage `i` is still the window's bit `a_i`. -/
theorem read_data (regs : Nat × Nat) (n p a r b i : Nat) (hi : i < n) (hn : n ≤ wE)
    (hpn : p + n ≤ nE) (hxc : xw + wE ≤ ctrl) (hcR : ctrl < R0) :
    windowOut (fun j ↦ xw + j) (fun j ↦ R0 + p + j) i b
      (zhWord pb wb xw wE ctrl PL R0 nE regs a r).testBit (xw + i) = a.testBit i := by
  rw [windowOut_contig xw (R0 + p) b _ i (Or.inl (by omega))]
  simp only
  rw [if_neg (by omega), if_neg (by omega), zhWord_bit, if_neg (by omega), if_neg (by omega),
    if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

end Labels

/-! ## The readout on one record branch -/

section Read

open GERunway (ixSet)
open GEFullStatePilot (hadS)
open GEWordContract (word Vec)
open FormalRV.Audit.Shared.Semiclassical (windowCells windowCells_superOf windowFactor stageFactor
  stageFactor_congr superOf_eq_outer testBit_add_two_pow_lt)
open FormalRV.QParamSpec.CorpusShor.QftInv (tb_band)
open Matrix

/-- The branch of the records `r` after `p` read bits: the prepared coset indices and the
exponent's first `p` bits in superposition, the registers given by `regsF`. -/
noncomputable def zhPhi (dim pb wb xw wE ctrl PL R0 nE : Nat) (regsF : (Nat × Nat) × Nat → Nat × Nat)
    (Pcm nA p r : Nat) : Vec dim :=
  ∑ x ∈ ixSet Pcm p, zhAmp Pcm nA p r x • word dim (zhWord pb wb xw wE ctrl PL R0 nE (regsF x) 0 r)

/-- The readout of the `w` bits from read position `p`: stage `i` reads window wire `xw + i` into
record `R0 + p + i` after the `(p + i) mod nA` rotations guarded by the records just below it. -/
noncomputable def zhRead (dim xw R0 nA p w : Nat) : BaseCom dim :=
  windowCells dim w (fun i ↦ xw + i) (fun i ↦ R0 + p + i) (fun i ↦ (p + i) % nA)
    (fun i t ↦ R0 + p + i - (1 + t)) (fun _ ↦ zAngle)

/-- The guards stage `i` reads on the branch `r` under the window's outcome word `b`. -/
def zhGuard (p r : Nat) (i b t : Nat) : Bool :=
  if t < p + i then (r + 2 ^ p * b).testBit (p + i - 1 - t) else false

/-- Extending the exponent by a window's bits `a`: the index pairs `(x, a)` are the indices of
the longer exponent. -/
theorem ix_extend_sum {M : Type*} [AddCommMonoid M] (Pcm p w : Nat)
    (f : (Nat × Nat) × Nat → M) :
    ∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), f (y.1.1, y.1.2 + 2 ^ p * y.2) =
      ∑ x ∈ ixSet Pcm (p + w), f x := by
  unfold ixSet
  rw [Finset.sum_product (s := (Finset.range (2 ^ Pcm) ×ˢ Finset.range (2 ^ Pcm)) ×ˢ
      Finset.range (2 ^ p)),
    Finset.sum_product (s := Finset.range (2 ^ Pcm) ×ˢ Finset.range (2 ^ Pcm)),
    Finset.sum_product (s := Finset.range (2 ^ Pcm) ×ˢ Finset.range (2 ^ Pcm))]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  rw [pow_add, FormalRV.QParamSpec.BasisAdaptiveReadout.sum_range_mul_split (2 ^ p)
    (fun e ↦ f (c, e)) (2 ^ w)]
  exact Finset.sum_comm

/-- ★ **The read bits' amplitude after one more window**: the window's Hadamards and stages
extend the product over the read bits. -/
theorem amp_step (Pcm nA p w r b a : Nat) (x : (Nat × Nat) × Nat) (hnA : 0 < nA)
    (h2 : p + w ≤ 2 * nA) (hr : r < 2 ^ p) (hx : x.2 < 2 ^ p) :
    zhAmp Pcm nA p r x * hadS w *
        windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ zAngle) (zhGuard p r) b
          (fun i ↦ a.testBit i) =
      zhAmp Pcm nA (p + w) (r + 2 ^ p * b) (x.1, x.2 + 2 ^ p * a) := by
  have e1 : ∏ j ∈ Finset.range p, zhBit nA j ((x.2 + 2 ^ p * a).testBit j) (r + 2 ^ p * b) =
      ∏ j ∈ Finset.range p, zhBit nA j (x.2.testBit j) r := by
    refine Finset.prod_congr rfl (fun j hj ↦ ?_)
    have hj' := Finset.mem_range.mp hj
    rw [testBit_add_two_pow_lt x.2 p j hj' a]
    exact zhBit_low nA j _ _ _ (by omega)
      (fun i hi ↦ testBit_add_two_pow_lt r p i (by omega) b)
  have e2 : hadS w * windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ zAngle) (zhGuard p r) b
      (fun i ↦ a.testBit i) =
      ∏ i ∈ Finset.range w, zhBit nA (p + i) ((x.2 + 2 ^ p * a).testBit (p + i))
        (r + 2 ^ p * b) := by
    unfold windowFactor
    rw [GEFullStatePilot.hadS, ← Finset.card_range w, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i hi ↦ ?_)
    have hi' := Finset.mem_range.mp hi
    have ha : (x.2 + 2 ^ p * a).testBit (p + i) = a.testBit i := by
      rw [tb_band x.2 a p (p + i) hx, if_neg (by omega), Nat.add_sub_cancel_left]
    have hb : b.testBit i = (r + 2 ^ p * b).testBit (p + i) := by
      rw [tb_band r b p (p + i) hr, if_neg (by omega), Nat.add_sub_cancel_left]
    rw [ha, hb, stageFactor_congr _ _ _ (fun t ↦ (r + 2 ^ p * b).testBit (p + i - 1 - t)) _ _
      (fun t ht ↦ by
        have ht' : t < (p + i) % nA := ht
        have := Nat.mod_le (p + i) nA
        simp only [zhGuard, if_pos (show t < p + i by omega)])]
    exact stage_zhBit nA (p + i) (a.testBit i) (r + 2 ^ p * b) hnA (by omega)
  unfold zhAmp
  simp only
  rw [Finset.prod_range_add, e1, ← e2]
  ring

variable {pb wb xw wE ctrl PL R0 nE : Nat}

/-- ★★ **The readout on one record branch**: after the window's Hadamards and multiplication,
branch `r` holds the words of the exponent extended by the window's bits `a`; the readout leaves
one branch per outcome word `b`, the branch `r + 2^p·b` of the longer exponent. -/
theorem window_read {dim : Nat} (regsF : (Nat × Nat) × Nat → Nat × Nat) (Pcm nA p w r : Nat)
    (hnA : 0 < nA) (hwE : w ≤ wE) (hpn : p + w ≤ nE) (h2 : p + w ≤ 2 * nA)
    (hxc : xw + wE ≤ ctrl) (hcR : ctrl < R0) (hfit : R0 + nE ≤ dim) (hr : r < 2 ^ p) :
    c_eval (zhRead dim xw R0 nA p w)
        ((∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (zhAmp Pcm nA p r y.1 * hadS w) •
            word dim (zhWord pb wb xw wE ctrl PL R0 nE (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2 r)) *
          (∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (zhAmp Pcm nA p r y.1 * hadS w) •
            word dim (zhWord pb wb xw wE ctrl PL R0 nE (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2 r))ᴴ) =
      ∑ b ∈ Finset.range (2 ^ w),
        zhPhi dim pb wb xw wE ctrl PL R0 nE regsF Pcm nA (p + w) (r + 2 ^ p * b) *
          (zhPhi dim pb wb xw wE ctrl PL R0 nE regsF Pcm nA (p + w) (r + 2 ^ p * b))ᴴ := by
  set S := ixSet Pcm p ×ˢ Finset.range (2 ^ w) with hS
  set α : ((Nat × Nat) × Nat) × Nat → ℂ := fun y ↦ zhAmp Pcm nA p r y.1 * hadS w with hα
  set F : ((Nat × Nat) × Nat) × Nat → Nat → Bool := fun y ↦
    (zhWord pb wb xw wE ctrl PL R0 nE (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2 r).testBit with hF
  have hmem : ∀ y ∈ S, y.1.2 < 2 ^ p ∧ y.2 < 2 ^ w := by
    intro y hy
    simp only [hS, ixSet, Finset.mem_product, Finset.mem_range] at hy
    exact ⟨hy.1.2, hy.2⟩
  have hsup : (∑ y ∈ S, α y • word dim (zhWord pb wb xw wE ctrl PL R0 nE
      (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2 r)) *
      (∑ y ∈ S, α y • word dim (zhWord pb wb xw wE ctrl PL R0 nE
        (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2 r))ᴴ =
      FormalRV.Shor.ProgramAdapters.CircPairRail.superOf dim S α F :=
    (superOf_eq_outer dim S α F).symm
  rw [hsup, zhRead, windowCells_superOf dim _ _ _ _ _ (fun i b t ↦ zhGuard p r i b t) S α F w
    (fun i hi ↦ by omega) (fun i hi ↦ by omega) (fun i hi ↦ by omega)
    (fun i hi t ht ↦ by omega)
    (fun i hi b y _ ↦ read_fresh _ w p y.2 r b i hi hwE hr hpn hxc hcR)
    (fun i hi b y _ t ht ↦ by
      have ht' : t < (p + i) % nA := ht
      have := Nat.mod_le (p + i) nA
      show _ = zhGuard p r i b t
      rw [show R0 + p + i - (1 + t) = R0 + (p + i - 1 - t) by omega,
        read_guard _ w p y.2 r b i (p + i - 1 - t) hi hwE hr hpn hxc hcR (by omega), zhGuard,
        if_pos (by omega)])
    (fun i hi b b' hbb ↦ by
      funext t
      show zhGuard p r i b t = zhGuard p r i b' t
      unfold zhGuard
      by_cases ht : t < p + i
      · rw [if_pos ht, if_pos ht, tb_band r b p _ hr, tb_band r b' p _ hr]
        split_ifs with h
        · rfl
        · exact hbb _ (by omega)
      · rw [if_neg ht, if_neg ht])]
  refine Finset.sum_congr rfl (fun b hb ↦ ?_)
  have hb' := Finset.mem_range.mp hb
  rw [superOf_eq_outer]
  have hv : ∑ y ∈ S, (α y * windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ zAngle)
        (fun i b t ↦ zhGuard p r i b t) b
        (fun i ↦ FormalRV.Audit.Shared.Semiclassical.windowOut (fun i ↦ xw + i)
          (fun i ↦ R0 + p + i) i b (F y) (xw + i))) •
        f_to_vec dim
          (FormalRV.Audit.Shared.Semiclassical.windowOut (fun i ↦ xw + i) (fun i ↦ R0 + p + i) w b
            (F y)) =
      zhPhi dim pb wb xw wE ctrl PL R0 nE regsF Pcm nA (p + w) (r + 2 ^ p * b) := by
    unfold zhPhi
    rw [← ix_extend_sum Pcm p w]
    refine Finset.sum_congr rfl (fun y hy ↦ ?_)
    obtain ⟨hy1, hy2⟩ := hmem y hy
    have hlab := zhWord_readOut (pb := pb) (wb := wb) (xw := xw) (wE := wE) (ctrl := ctrl)
      (PL := PL) (R0 := R0) (nE := nE) (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) w p y.2 r b hwE hy2 hr
      hb' hpn hxc hcR
    have hfac : windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ zAngle)
        (fun i b t ↦ zhGuard p r i b t) b
        (fun i ↦ FormalRV.Audit.Shared.Semiclassical.windowOut (fun i ↦ xw + i)
          (fun i ↦ R0 + p + i) i b (F y) (xw + i)) =
        windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ zAngle) (zhGuard p r) b
          (fun i ↦ y.2.testBit i) := by
      unfold windowFactor
      refine Finset.prod_congr rfl (fun i hi ↦ ?_)
      beta_reduce
      rw [hF]
      beta_reduce
      rw [read_data _ w p y.2 r b i (Finset.mem_range.mp hi) hwE hpn hxc hcR]
    simp only [hF] at hfac ⊢
    rw [hfac, hlab, hα]
    simp only
    rw [amp_step Pcm nA p w r b y.2 y.1 hnA h2 hr hy1]
    rfl
  rw [hv]

end Read

/-! ## One window on the branch family -/

section Step

open GERunway (ixSet mrPreN)
open GEFullStatePilot (hadS)
open GEWordContract (word PairAction MargAction Cells mem_gapRest gapRest_lt gapWires)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open scoped ComplexOrder
open FormalRV.QParamSpec.Hoare (ComAvoids c_eval_forgetRest_comm mem_zeroBandCells)
open FormalRV.Audit.Shared.Semiclassical (windowCells_avoids)
open Matrix

variable {pb wb xw wE ctrl PL R0 nE : Nat}

/-- ★★★ **One window of the driver on the branch family.**  The earlier windows' multiplication
records `B` forgotten, the state is the sum over the record words `r < 2^p` of the branches
`zhPhi … p r`; after the window's Hadamards, its multiplication (whose records are forgotten
too) and its readout of `w` bits, it is the sum over `r < 2^(p+w)` of the branches of the
extended exponent, the registers moved by the multiplication (`hreg`). -/
theorem window_step {dim : Nat} (T : Nat → Nat) {P G L ob az nZ cb nR wM m nW tSize : Nat}
    (hPL : PL = P * L)
    (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob) (hoz : ob + P * (L + 1) ≤ az)
    (hzx : az + nZ ≤ xw) (hxc : xw + wE ≤ ctrl) (hcc : ctrl < cb) (hcR : cb + nR ≤ R0)
    (hfit : R0 + nE ≤ dim)
    (M : BaseCom dim) (regsF regsF' : (Nat × Nat) × Nat → Nat × Nat) (Pcm nA p w : Nat)
    (hnA : 0 < nA) (hwE : w ≤ wE) (hpn : p + w ≤ nE) (h2 : p + w ≤ 2 * nA)
    (hH : PairAction (FormalRV.QParam.Ex1.hBandCom dim xw w) (fun z ↦ setRegN z xw w 0)
      (fun z ↦ hadS w • ∑ a ∈ Finset.range (2 ^ w), word dim (setRegN z xw w a)))
    (hM : MargAction M (mrPreN P L pb wb ob az nZ ctrl cb nR)
      (restWires dim (gapWires dim cb (cb + nR)))
      (mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR))
    (hreg : ∀ x ∈ ixSet Pcm p, ∀ a < 2 ^ w, ∀ r,
      mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR
          (zhWord pb wb xw wE ctrl PL R0 nE (regsF x) a r) =
        zhWord pb wb xw wE ctrl PL R0 nE (regsF' (x.1, x.2 + 2 ^ p * a)) a r)
    (B : List Nat) (hB : ∀ q ∈ B, ctrl < q ∧ q < cb)
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef)
    (hret : forgetRest dim B ρ = ∑ r ∈ Finset.range (2 ^ p),
      zhPhi dim pb wb xw wE ctrl PL R0 nE regsF Pcm nA p r *
        (zhPhi dim pb wb xw wE ctrl PL R0 nE regsF Pcm nA p r)ᴴ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + nR)) ++ B)
        (c_eval (zhRead dim xw R0 nA p w)
          (c_eval M (c_eval (FormalRV.QParam.Ex1.hBandCom dim xw w) ρ))) =
      ∑ r ∈ Finset.range (2 ^ (p + w)),
        zhPhi dim pb wb xw wE ctrl PL R0 nE regsF' Pcm nA (p + w) r *
          (zhPhi dim pb wb xw wE ctrl PL R0 nE regsF' Pcm nA (p + w) r)ᴴ := by
  have hPL1 : P * (L + 1) = P * L + P := by ring
  set R := restWires dim (gapWires dim cb (cb + nR)) with hRd
  have hRm : ∀ q ∈ R, cb ≤ q ∧ q < cb + nR := fun q hq ↦ (mem_gapRest (by omega) q).mp hq
  have hRlt : ∀ q ∈ R, q < dim := gapRest_lt (by omega)
  have hlt : ∀ (regs : Nat × Nat) (a r : Nat), zhWord pb wb xw wE ctrl PL R0 nE regs a r < 2 ^ dim :=
    fun regs a r ↦ zhWord_lt (by subst hPL; omega) (by subst hPL; omega) hxc (by omega) hfit
      regs a r
  have hnot : ∀ q, ctrl < q → q < cb → ¬ MulWrites P L pb wb ob az nZ ctrl cb nR q := by
    intro q h1 h2 h
    unfold MulWrites at h
    omega
  -- the Hadamards and the multiplication
  have hHM := step_HM (FormalRV.QParam.Ex1.hBandCom dim xw w) M (fun z ↦ setRegN z xw w 0)
    (fun z ↦ hadS w • ∑ a ∈ Finset.range (2 ^ w), word dim (setRegN z xw w a))
    (mrPreN P L pb wb ob az nZ ctrl cb nR)
    (mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR) R B
    (mulCells P L pb wb ob az nZ ctrl cb nR) hH
    (fun q hq ↦ hBandCom_avoids dim xw q w (by have := hB q hq; omega)) hM hRlt
    (fun q hq ↦ by have := hB q hq; omega)
    (fun c hc q hq ↦ by
      have := hB q hq
      unfold mulCells at hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
      all_goals first
        | (obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hc; dsimp only; omega)
        | (subst hc; dsimp only; omega))
    (fun x _ hx ↦ mulCells_pre x hx)
    (fun x _ _ q hq ↦ mulOut_off x q (hnot q (hB q hq).1 (hB q hq).2))
    (fun x _ _ ↦ mulOut_clrN B x (fun q hq ↦ ⟨hnot q (hB q hq).1 (hB q hq).2,
      Or.inr (by have := hB q hq; omega)⟩))
    (fun x _ _ q hq ↦ mulOut_band x q (hRm q hq).1 (hRm q hq).2)
    (Finset.range (2 ^ p)) (ixSet Pcm p) (Finset.range (2 ^ w))
    (fun r x ↦ zhAmp Pcm nA p r x) (fun r x ↦ zhWord pb wb xw wE ctrl PL R0 nE (regsF x) 0 r)
    (fun _ ↦ hadS w) (fun r x a ↦ zhWord pb wb xw wE ctrl PL R0 nE (regsF x) a r)
    (fun r _ x _ ↦ ⟨hlt _ _ _, zhWord_setWin hxc (by omega) _ r w 0 hwE (Nat.two_pow_pos w)⟩)
    (fun r _ x _ ↦ by
      beta_reduce
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun a ha ↦ ?_)
      rw [zhWord_setWin hxc (by omega) _ r w a hwE (Finset.mem_range.mp ha)])
    (fun r _ x _ a _ ↦ ⟨hlt _ _ _, zhWord_cells hPL hpw hwo hoz hzx hxc hcc hcR _ a r⟩)
    ρ hρ hret
  -- the readout commutes with forgetting the records
  have hW : ∀ q ∈ R ++ B, ComAvoids q (zhRead dim xw R0 nA p w) := by
    intro q hq
    have hq' : ctrl < q ∧ q < R0 := by
      rcases List.mem_append.mp hq with h | h
      · have := hRm q h; omega
      · have := hB q h; omega
    exact windowCells_avoids dim w _ _ _ _ _ q (fun i hi ↦ ⟨by omega, by omega, fun t ht ↦ by
      have ht' : t < (p + i) % nA := ht
      have := Nat.mod_le (p + i) nA
      omega⟩)
  rw [← c_eval_forgetRest_comm _ hW, hHM, c_eval_finset_sum]
  -- the readout, branch by branch
  have hbr : ∀ r ∈ Finset.range (2 ^ p),
      c_eval (zhRead dim xw R0 nA p w)
        ((∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (zhAmp Pcm nA p r y.1 * hadS w) •
          word dim (mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR
            (zhWord pb wb xw wE ctrl PL R0 nE (regsF y.1) y.2 r))) *
          (∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (zhAmp Pcm nA p r y.1 * hadS w) •
          word dim (mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR
            (zhWord pb wb xw wE ctrl PL R0 nE (regsF y.1) y.2 r)))ᴴ) =
      ∑ b ∈ Finset.range (2 ^ w),
        zhPhi dim pb wb xw wE ctrl PL R0 nE regsF' Pcm nA (p + w) (r + 2 ^ p * b) *
          (zhPhi dim pb wb xw wE ctrl PL R0 nE regsF' Pcm nA (p + w) (r + 2 ^ p * b))ᴴ := by
    intro r hr
    have hsum : ∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (zhAmp Pcm nA p r y.1 * hadS w) •
        word dim (mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM cb nR
          (zhWord pb wb xw wE ctrl PL R0 nE (regsF y.1) y.2 r)) =
        ∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (zhAmp Pcm nA p r y.1 * hadS w) •
          word dim (zhWord pb wb xw wE ctrl PL R0 nE (regsF' (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2 r) := by
      refine Finset.sum_congr rfl (fun y hy ↦ ?_)
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
      rw [hreg y.1 hy1 y.2 (Finset.mem_range.mp hy2) r]
    rw [hsum]
    exact window_read regsF' Pcm nA p w r hnA hwE hpn h2 hxc (by omega) hfit
      (Finset.mem_range.mp hr)
  rw [Finset.sum_congr rfl hbr, Finset.sum_comm, pow_add,
    FormalRV.QParamSpec.BasisAdaptiveReadout.sum_range_mul_split (2 ^ p) _ (2 ^ w)]

end Step

#verify_clean hBandCom_avoids
#verify_clean zhWord_cells
#verify_clean read_fresh
#verify_clean read_guard
#verify_clean read_data
#verify_clean ix_extend_sum
#verify_clean amp_step
#verify_clean window_read
#verify_clean window_step

end FormalRV.Audit.Zhou2025.Driver
