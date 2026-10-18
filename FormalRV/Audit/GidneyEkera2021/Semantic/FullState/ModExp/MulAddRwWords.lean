import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.PairAfter
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwWindow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MarginalLoop

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gMultiplyAddRwLoaded` with runways: the words of one pass

The source register is folded, each window's `gLaRwAtLoaded` row adds its entry into the target
piece by piece, and the source is unfolded. -/

namespace GERunway

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open GEFullStatePilot GEWordContract
open Matrix
open scoped ComplexOrder

/-! ### The accumulated target -/

theorem list_sum_range (f : Nat → Nat) : ∀ n,
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
      Finset.sum_range_succ]
    simp

theorem rlaN_sum (P L g x y : Nat) : rlaN P L g x y = ∑ p ∈ Finset.range P,
    ((x >>> (p * L)) % 2 ^ L + (y >>> (p * g)) % 2 ^ g) % 2 ^ L * 2 ^ (p * L) := by
  unfold rlaN
  rw [list_sum_range]
  simp only [Nat.shiftRight_eq_div_pow]

/-- window `k`'s entry of the pass's table, at the virtual word's window `k` -/
def mrEnt (T : Nat → Nat) (P g L m pass nW tSize wE wM y e k : Nat) : Nat :=
  T (((2 * m + pass) * nW + k) * tSize + e + 2 ^ wE * ((vwWordN P g L y >>> (k * wM)) % 2 ^ wM))

/-- the target after the first `k` windows, each piece plus its share of the entries; at
`k = numWinMul` the source define `rwPassSum` -/
def mrAccN (T : Nat → Nat) (P g L m pass nW tSize wE wM x y e k : Nat) : Nat :=
  ∑ p ∈ Finset.range P, ((x >>> (p * L)) % 2 ^ L + ∑ j ∈ Finset.range k,
    (mrEnt T P g L m pass nW tSize wE wM y e j >>> (p * g)) % 2 ^ g) % 2 ^ L * 2 ^ (p * L)

section Acc

variable (T : Nat → Nat) (P g L m pass nW tSize wE wM x y e : Nat)

theorem mrAcc_lt (k : Nat) : mrAccN T P g L m pass nW tSize wE wM x y e k < 2 ^ (P * L) :=
  digits_lt (fun _ _ ↦ Nat.mod_lt _ (Nat.two_pow_pos L))

theorem mrAcc_zero : mrAccN T P g L m pass nW tSize wE wM x y e 0 = x % 2 ^ (P * L) := by
  unfold mrAccN
  simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.mod_mod]
  exact digits_mod L x P

theorem mrAcc_succ (k : Nat) :
    rlaN P L g (mrAccN T P g L m pass nW tSize wE wM x y e k)
      (mrEnt T P g L m pass nW tSize wE wM y e k) =
      mrAccN T P g L m pass nW tSize wE wM x y e (k + 1) := by
  rw [rlaN_sum]
  unfold mrAccN
  refine Finset.sum_congr rfl (fun p hp ↦ ?_)
  rw [Finset.mem_range] at hp
  have h := pcN_digits (L := L) (n := P) (a := fun p ↦ ((x >>> (p * L)) % 2 ^ L +
    ∑ j ∈ Finset.range k, (mrEnt T P g L m pass nW tSize wE wM y e j >>> (p * g)) % 2 ^ g) %
      2 ^ L) (fun _ _ ↦ Nat.mod_lt _ (Nat.two_pow_pos L)) hp
  beta_reduce at h
  unfold pcN at h
  rw [h, Finset.sum_range_succ, Nat.mod_add_mod, Nat.add_assoc]

end Acc

/-! ### The fold writes and reads only its register -/

section FoldFrame

variable {G L R P : Nat}

theorem testBit_rwFoldN_out {z q : Nat} (hGL : G ≤ L)
    (hq : q < R ∨ R + P * (L + 1) ≤ q) :
    ∀ n, n ≤ P - 1 → (rwFoldN G L R P n z).testBit q = z.testBit q := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have e0 : P * (L + 1) = P * L + P := by ring
    have e3 : (n + 1) * L + L ≤ P * L := by
      have := Nat.mul_le_mul_right L (show n + 2 ≤ P by omega)
      rwa [show (n + 2) * L = (n + 1) * L + L by ring] at this
    have c1 : ¬(R + P * L + n ≤ q ∧ q < R + P * L + n + 1) := by omega
    have c2 : ¬(R + (n + 1) * L ≤ q ∧ q < R + (n + 1) * L + (L - G)) := by omega
    rw [rwFoldN, testBit_setRegN, if_neg c1, testBit_setRegN, if_neg c2, ih (by omega)]

/-- the fold's bits depend on its register and the bit itself -/
theorem rwFoldN_congr {x y q : Nat} (hGL : G ≤ L)
    (hxy : ∀ j, R ≤ j → j < R + P * (L + 1) → x.testBit j = y.testBit j)
    (hq : x.testBit q = y.testBit q) :
    ∀ n, n ≤ P - 1 → (rwFoldN G L R P n x).testBit q = (rwFoldN G L R P n y).testBit q := by
  intro n
  induction n with
  | zero => intro _; exact hq
  | succ n ih =>
    intro hn
    have e0 : P * (L + 1) = P * L + P := by ring
    have e3 : (n + 1) * L + L ≤ P * L := by
      have := Nat.mul_le_mul_right L (show n + 2 ≤ P by omega)
      rwa [show (n + 2) * L = (n + 1) * L + L by ring] at this
    have e4 : (n + 1) * L = n * L + L := by ring
    have hs : fSumN G L R x n = fSumN G L R y n := by
      unfold fSumN
      congr 1 <;> apply getRegN_congr <;> intro j hj <;> apply hxy <;> omega
    rw [rwFoldN, rwFoldN, testBit_setRegN, testBit_setRegN, testBit_setRegN, testBit_setRegN, hs,
      ih (by omega)]

theorem bandFrame_rwFold {lo hi n : Nat} (hGL : G ≤ L) (hn : n ≤ P - 1)
    (hd : R + P * (L + 1) ≤ lo ∨ hi ≤ R) :
    BandFrame (fun x ↦ rwFoldN G L R P n x) lo hi :=
  ⟨fun x w h1 h2 ↦ testBit_rwFoldN_out hGL (by omega) n hn,
   fun x y hxy q hq ↦ rwFoldN_congr hGL (fun j h1 h2 ↦ hxy j (by omega)) (hxy q hq) n hn⟩

/-- the fold commutes with a write elsewhere -/
theorem rwFoldN_setRegN {b m v : Nat} (z : Nat) (hGL : G ≤ L)
    (hd : b + m ≤ R ∨ R + P * (L + 1) ≤ b) :
    ∀ n, n ≤ P - 1 →
      rwFoldN G L R P n (setRegN z b m v) = setRegN (rwFoldN G L R P n z) b m v := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have e0 : P * (L + 1) = P * L + P := by ring
    have e3 : (n + 1) * L + L ≤ P * L := by
      have := Nat.mul_le_mul_right L (show n + 2 ≤ P by omega)
      rwa [show (n + 2) * L = (n + 1) * L + L by ring] at this
    have e4 : (n + 1) * L = n * L + L := by ring
    have hs : fSumN G L R (setRegN z b m v) n = fSumN G L R z n := by
      unfold fSumN
      rw [getRegN_setRegN_off (by omega), getRegN_setRegN_off (by omega)]
    rw [rwFoldN, rwFoldN, ih (by omega), hs,
      setRegN_comm (z := rwFoldN G L R P n z) (b := b) (n := m) (v := v) (by omega),
      setRegN_comm (b := b) (n := m) (v := v) (by omega)]

end FoldFrame

/-! ### The pass's words -/

/-- both registers' carry cells, the lookup-output area, the zones and the control -/
def mrClrN (P L pb wb ob az nZ ctrl z : Nat) : Nat :=
  setRegN (setRegN (setRegN (setRegN (setRegN z (pb + P * L) P 0) (wb + P * L) P 0) ob
    (P * (L + 1)) 0) az nZ 0) ctrl 1 1

def mrPreN (P L pb wb ob az nZ ctrl cb nR z : Nat) : Nat :=
  setRegN (mrClrN P L pb wb ob az nZ ctrl z) cb nR 0

/-- Clearing the arithmetic workspace leaves every wire outside its written bands unchanged. -/
theorem mrClrN_testBit_out {P L pb wb ob az nZ ctrl z q : Nat}
    (hp : q < pb + P * L ∨ pb + P * L + P ≤ q)
    (hw : q < wb + P * L ∨ wb + P * L + P ≤ q)
    (ho : q < ob ∨ ob + P * (L + 1) ≤ q)
    (ha : q < az ∨ az + nZ ≤ q) (hc : q ≠ ctrl) :
    (mrClrN P L pb wb ob az nZ ctrl z).testBit q = z.testBit q := by
  simp (disch := omega) only [mrClrN, testBit_setRegN_out]

/-- Admitting a multiplication input also leaves wires outside its fresh record band unchanged. -/
theorem mrPreN_testBit_out {P L pb wb ob az nZ ctrl cb nR z q : Nat}
    (hp : q < pb + P * L ∨ pb + P * L + P ≤ q)
    (hw : q < wb + P * L ∨ wb + P * L + P ≤ q)
    (ho : q < ob ∨ ob + P * (L + 1) ≤ q)
    (ha : q < az ∨ az + nZ ≤ q) (hc : q ≠ ctrl)
    (hr : q < cb ∨ cb + nR ≤ q) :
    (mrPreN P L pb wb ob az nZ ctrl cb nR z).testBit q = z.testBit q := by
  rw [mrPreN, testBit_setRegN_out hr, mrClrN_testBit_out hp hw ho ha hc]

/-- The fixed arithmetic workspace writes neither read nor write a disjoint band. -/
theorem bandFrame_mrClrN {P L pb wb ob az nZ ctrl lo hi : Nat}
    (hp : pb + P * L + P ≤ lo ∨ hi ≤ pb + P * L)
    (hw : wb + P * L + P ≤ lo ∨ hi ≤ wb + P * L)
    (ho : ob + P * (L + 1) ≤ lo ∨ hi ≤ ob)
    (ha : az + nZ ≤ lo ∨ hi ≤ az)
    (hc : ctrl + 1 ≤ lo ∨ hi ≤ ctrl) :
    BandFrame (mrClrN P L pb wb ob az nZ ctrl) lo hi := by
  unfold mrClrN
  exact ((((bandFrame_setRegN _ _ 0 _ _ hp).comp
    (bandFrame_setRegN _ _ 0 _ _ hw)).comp
    (bandFrame_setRegN _ _ 0 _ _ ho)).comp
    (bandFrame_setRegN _ _ 0 _ _ ha)).comp
    (bandFrame_setRegN _ _ 1 _ _ hc)

/-- Input admission neither reads nor writes a band disjoint from its six fixed writes. -/
theorem bandFrame_mrPreN {P L pb wb ob az nZ ctrl cb nR lo hi : Nat}
    (hp : pb + P * L + P ≤ lo ∨ hi ≤ pb + P * L)
    (hw : wb + P * L + P ≤ lo ∨ hi ≤ wb + P * L)
    (ho : ob + P * (L + 1) ≤ lo ∨ hi ≤ ob)
    (ha : az + nZ ≤ lo ∨ hi ≤ az)
    (hc : ctrl + 1 ≤ lo ∨ hi ≤ ctrl) (hr : cb + nR ≤ lo ∨ hi ≤ cb) :
    BandFrame (mrPreN P L pb wb ob az nZ ctrl cb nR) lo hi :=
  (bandFrame_mrClrN hp hw ho ha hc).comp
    (bandFrame_setRegN _ _ 0 _ _ hr)

#verify_clean mrClrN_testBit_out
#verify_clean mrPreN_testBit_out
#verify_clean bandFrame_mrClrN
#verify_clean bandFrame_mrPreN

/-- the input with its source folded -/
def mrFN (P g L pb wb ob sr az nZ ctrl cb nR z : Nat) : Nat :=
  rwFoldN g L sr P (P - 1) (mrPreN P L pb wb ob az nZ ctrl cb nR z)

/-- the target after the first `k` windows, read from the pass's input -/
def mrAt (T : Nat → Nat) (P g L tg sr eW m pass nW tSize wE wM k z : Nat) : Nat :=
  mrAccN T P g L m pass nW tSize wE wM (getRegN z tg (P * L)) (getRegN z sr (P * L))
    (getRegN z eW wE) k

/-- the word before window `k`'s row -/
def mrStN (T : Nat → Nat)
    (P g L pb wb ob tg sr az nZ ctrl cb nR eW m pass nW tSize wE wM k z : Nat) : Nat :=
  setRegN (mrFN P g L pb wb ob sr az nZ ctrl cb nR z) tg (P * L)
    (mrAt T P g L tg sr eW m pass nW tSize wE wM k z)

/-- the word after the windows, before the unfold reads it -/
def mrWN (T : Nat → Nat)
    (P g L pb wb ob tg sr az nZ ctrl cb nR eW m pass nW tSize wE wM z : Nat) : Nat :=
  setRegN (mrPreN P L pb wb ob az nZ ctrl cb nR z) tg (P * L)
    (mrAt T P g L tg sr eW m pass nW tSize wE wM nW z)

/-- the pass's output -/
def mrQN (T : Nat → Nat) (P g L pb wb ob tg sr az nZ ctrl eW m pass nW tSize wE wM z : Nat) :
    Nat :=
  setRegN (mrClrN P L pb wb ob az nZ ctrl z) tg (P * L)
    (mrAt T P g L tg sr eW m pass nW tSize wE wM nW z)

/-- the pass's layout: the source and target are the two runway registers, in either order,
then the lookup-output area -/
structure MRLay (dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb : Nat) : Prop where
  hwE : 0 < wE
  hwM : 0 < wM
  hP : 0 < P
  hg : 0 < g
  hgL : g < L
  hL2 : L < 2 * g
  hpw : pb + P * (L + 1) ≤ wb
  hwo : wb + P * (L + 1) ≤ ob
  hoz : ob + P * (L + 1) ≤ az
  hze : az + lwS wE wM ≤ eb
  hec : eb + (ew + 1) * wE ≤ ctrl
  hcc : ctrl < cb
  hcbd : cb + nW * laM (wE + wM) W ≤ dim
  hts : (tg = wb ∧ sr = pb) ∨ (tg = pb ∧ sr = wb)

section MRSteps

variable {dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb m pass tSize : Nat} {T : Nat → Nat}

theorem mrF_out {nZ nR : Nat} (hgL : g ≤ L) {z q : Nat} (hq : q < sr ∨ sr + P * (L + 1) ≤ q) :
    (mrFN P g L pb wb ob sr az nZ ctrl cb nR z).testBit q =
      (mrPreN P L pb wb ob az nZ ctrl cb nR z).testBit q :=
  testBit_rwFoldN_out hgL hq (P - 1) le_rfl

theorem mr_geom (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) :
    RwGeom dim P g L sr ob := by
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have : L + 1 ≤ P * (L + 1) := Nat.le_mul_of_pos_left _ hP
  exact ⟨hg, hgL, hL2, by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, by omega⟩

theorem mrPre_lt (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) {z : Nat}
    (hz : z < 2 ^ dim) :
    mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) z < 2 ^ dim := by
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  unfold mrPreN mrClrN
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega))
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)

theorem mr_lt (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) (k : Nat) {z : Nat}
    (hz : z < 2 ^ dim) :
    mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) (eb + ew * wE)
      m pass nW tSize wE wM k z < 2 ^ dim := by
  have Gm := mr_geom Y
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  unfold mrStN mrFN
  exact setRegN_lt (rwFoldN_lt Gm (mrPre_lt Y hz) (P - 1) (by omega))
    (by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)

/-- the six regions of a window's row -/
theorem mr_regions (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) {k : Nat}
    (q : Nat) :
    (tg ≤ q ∧ q < tg + P * L) ∨ (ob ≤ q ∧ q < ob + P * (L + 1)) ∨
      (az ≤ q ∧ q < az + lwS wE wM) ∨ q = ctrl ∨
      (cb + k * laM (wE + wM) W ≤ q ∧ q < cb + k * laM (wE + wM) W + laM (wE + wM) W) ∨
      ((q < tg ∨ tg + P * L ≤ q) ∧ (q < ob ∨ ob + P * (L + 1) ≤ q) ∧
        (q < az ∨ az + lwS wE wM ≤ q) ∧ q ≠ ctrl ∧
        (q < cb + k * laM (wE + wM) W ∨ cb + k * laM (wE + wM) W + laM (wE + wM) W ≤ q)) := by
  omega

/-- ★ window `k`'s row admits the word before it -/
theorem mr_adm (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) {k : Nat}
    (hk : k < nW) (z : Nat) :
    lwPreN P L ob (az) (lwS wE wM) ctrl (cb + k * laM (wE + wM) W)
      (laM (wE + wM) W)
      (mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k z) =
      mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k z := by
  have hr := mr_regions (k := k) Y
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have hgL' : g ≤ L := le_of_lt hgL
  have e : P * (L + 1) = P * L + P := by ring
  have hkM : (k + 1) * laM (wE + wM) W ≤ nW * laM (wE + wM) W := Nat.mul_le_mul_right _ hk
  have e2 : (k + 1) * laM (wE + wM) W = k * laM (wE + wM) W + laM (wE + wM) W := Nat.succ_mul _ _
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  unfold lwPreN lwClrN
  apply Nat.eq_of_testBit_eq
  intro q
  rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr q with h | h | h | h | h | h <;>
    simp (disch := omega) only [mrStN, testBit_setRegN_in, testBit_setRegN_out, mrF_out hgL',
      mrPreN, mrClrN, Nat.zero_testBit, Nat.sub_self]

theorem mr_tgt (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) (k z : Nat) :
    getRegN (mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM k z) tg (P * L) =
      mrAt T P g L tg sr (eb + ew * wE) m pass nW tSize wE wM k z := by
  unfold mrStN mrAt
  rw [getRegN_setRegN_same, Nat.mod_eq_of_lt (mrAcc_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _)]

theorem mr_eW (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) (k z : Nat) :
    getRegN (mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM k z) (eb + ew * wE) wE =
      getRegN z (eb + ew * wE) wE := by
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have hgL' : g ≤ L := le_of_lt hgL
  have e : P * (L + 1) = P * L + P := by ring
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  exact getRegN_congr (fun j hj ↦ by
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) only [mrStN, testBit_setRegN_out, mrF_out hgL', mrPreN, mrClrN])

theorem mr_src (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) (z : Nat) :
    getRegN (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) z) sr (P * L) =
      getRegN z sr (P * L) := by
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  exact getRegN_congr (fun j hj ↦ by
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) only [testBit_setRegN_out, mrPreN, mrClrN])

/-- ★ window `k` read from the folded source is window `k` of the source's virtual word -/
theorem mr_vw (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) (k z : Nat) :
    vwWindowN P g L sr wM k (mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb
      (nW * laM (wE + wM) W) (eb + ew * wE) m pass nW tSize wE wM k z) =
      (vwWordN P g L (getRegN z sr (P * L)) >>> (k * wM)) % 2 ^ wM := by
  have hs := mr_src Y z
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  rw [vw_congr (y := mrFN P g L pb wb ob sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) z)
    hP hg (le_of_lt hgL) (fun q h1 h2 ↦ by
      unfold mrStN
      rw [testBit_setRegN_out (by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)])]
  unfold mrFN
  rw [vwWindow_fold hP (le_of_lt hgL), hs]

/-- ★ window `k`'s row takes the word before it to the word before window `k + 1` -/
theorem mr_step (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) {k : Nat}
    (hk : k < nW) (z : Nat) :
    setRegN (lrQN P L g tg ob (az) (lwS wE wM) ctrl eb ew sr k wE wM
      (((2 * m + pass) * nW + k) * tSize) T
      (mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k z))
      (cb + k * laM (wE + wM) W)
      (cb + k * laM (wE + wM) W + laM (wE + wM) W - (cb + k * laM (wE + wM) W)) 0 =
      mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM (k + 1) z := by
  have hA := mr_tgt (T := T) (m := m) (pass := pass) (tSize := tSize) Y k z
  have hE := mr_eW (T := T) (m := m) (pass := pass) (tSize := tSize) Y k z
  have hV := mr_vw (T := T) (m := m) (pass := pass) (tSize := tSize) Y k z
  have hS : rlaN P L g (mrAt T P g L tg sr (eb + ew * wE) m pass nW tSize wE wM k z)
      (T (((2 * m + pass) * nW + k) * tSize + getRegN z (eb + ew * wE) wE +
        2 ^ wE * ((vwWordN P g L (getRegN z sr (P * L)) >>> (k * wM)) % 2 ^ wM))) =
      mrAt T P g L tg sr (eb + ew * wE) m pass nW tSize wE wM (k + 1) z :=
    mrAcc_succ _ _ _ _ _ _ _ _ _ _ _ _ _ k
  have hr := mr_regions (k := k) Y
  unfold lrQN
  rw [hA, hE, hV, hS]
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have hgL' : g ≤ L := le_of_lt hgL
  have e : P * (L + 1) = P * L + P := by ring
  have hkM : (k + 1) * laM (wE + wM) W ≤ nW * laM (wE + wM) W := Nat.mul_le_mul_right _ hk
  have e2 : (k + 1) * laM (wE + wM) W = k * laM (wE + wM) W + laM (wE + wM) W := Nat.succ_mul _ _
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  apply Nat.eq_of_testBit_eq
  intro q
  rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr q with h | h | h | h | h | h <;>
    simp (disch := omega) only [lwClrN, mrStN, testBit_setRegN_in, testBit_setRegN_out,
      mrF_out hgL', mrPreN, mrClrN, Nat.zero_testBit, Nat.sub_self]

theorem mr_st0 (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) (z : Nat) :
    mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM 0 z =
      mrFN P g L pb wb ob sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) z := by
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have hgL' : g ≤ L := le_of_lt hgL
  have e : P * (L + 1) = P * L + P := by ring
  unfold mrStN mrAt
  rw [mrAcc_zero]
  apply setRegN_eq_self
  have h1 : getRegN z tg (P * L) % 2 ^ (P * L) = getRegN z tg (P * L) :=
    Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.mod_mod, h1]
  exact getRegN_congr (fun j hj ↦ by
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (disch := omega) only [mrF_out hgL', mrPreN, mrClrN, testBit_setRegN_out])

theorem mr_pre_clr (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) (z : Nat) :
    clrFoldN g L P sr ob
      (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) z) =
      mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) z := by
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  have : L + 1 ≤ P * (L + 1) := Nat.le_mul_of_pos_left _ hP
  unfold clrFoldN
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq1 : ob ≤ q ∧ q < ob + (L - g + 2)
  · rw [testBit_setRegN_in hq1.1 hq1.2, Nat.zero_testBit]
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (disch := omega) only [mrPreN, mrClrN, testBit_setRegN_in, testBit_setRegN_out,
        Nat.zero_testBit]
  · rw [testBit_setRegN_out (by omega)]
    by_cases hq : sr + P * L ≤ q ∧ q < sr + P * L + P
    · rw [testBit_setRegN_in hq.1 hq.2, Nat.zero_testBit]
      rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp (disch := omega) only [mrPreN, mrClrN, testBit_setRegN_in, testBit_setRegN_out,
          Nat.zero_testBit]
    · rw [testBit_setRegN_out (by omega)]

theorem mrW_lt (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) {z : Nat}
    (hz : z < 2 ^ dim) :
    mrWN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) (eb + ew * wE)
      m pass nW tSize wE wM z < 2 ^ dim := by
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  exact setRegN_lt (mrPre_lt Y hz) (by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)

/-- after the windows: the fold of the target-written input, as the unfold admits it -/
theorem mr_fin (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) (z : Nat) :
    mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM nW z =
      rwFoldN g L sr P (P - 1) (clrFoldN g L P sr ob (mrWN T P g L pb wb ob tg sr az
        (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) (eb + ew * wE) m pass nW tSize wE wM
        z)) := by
  have hc := mr_pre_clr Y z
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  unfold clrFoldN at hc
  unfold mrWN clrFoldN
  rw [setRegN_comm (b := tg) (n := P * L) (b' := sr + P * L) (n' := P)
    (by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega),
    setRegN_comm (b := tg) (n := P * L) (b' := ob) (n' := L - g + 2)
    (by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega), hc,
    rwFoldN_setRegN _ (le_of_lt hgL) (by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (P - 1) le_rfl]
  rfl

/-- the unfold's output is the pass's output, records cleared -/
theorem mr_out (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) (z : Nat) :
    clrFoldN g L P sr ob (mrWN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb
      (nW * laM (wE + wM) W) (eb + ew * wE) m pass nW tSize wE wM z) =
      setRegN (mrQN T P g L pb wb ob tg sr az (lwS wE wM) ctrl (eb + ew * wE) m pass nW tSize
        wE wM z) cb (cb + nW * laM (wE + wM) W - cb) 0 := by
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  have : L + 1 ≤ P * (L + 1) := Nat.le_mul_of_pos_left _ hP
  unfold clrFoldN mrWN mrQN mrPreN
  rw [Nat.add_sub_cancel_left]
  apply Nat.eq_of_testBit_eq
  intro q
  have hr : (sr + P * L ≤ q ∧ q < sr + P * L + P) ∨ (ob ≤ q ∧ q < ob + (L - g + 2)) ∨
      (tg ≤ q ∧ q < tg + P * L) ∨ (cb ≤ q ∧ q < cb + nW * laM (wE + wM) W) ∨
      ((q < sr + P * L ∨ sr + P * L + P ≤ q) ∧ (q < ob ∨ ob + (L - g + 2) ≤ q) ∧
        (q < tg ∨ tg + P * L ≤ q) ∧ (q < cb ∨ cb + nW * laM (wE + wM) W ≤ q)) := by omega
  rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with h | h | h | h | h <;>
    simp (disch := omega) only [mrClrN, testBit_setRegN_in, testBit_setRegN_out, Nat.zero_testBit]

theorem mr_fI (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) {k : Nat}
    (hk : k < nW) :
    BandFrame (lwPreN P L ob (az) (lwS wE wM) ctrl (cb + k * laM (wE + wM) W)
      (laM (wE + wM) W)) cb (cb + k * laM (wE + wM) W) := by
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  exact (((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))).comp
    (bandFrame_setRegN _ _ 0 _ _ (Or.inr le_rfl))

theorem mr_fO (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb) {k : Nat}
    (hk : k < nW) :
    BandFrame (fun z ↦ setRegN (lrQN P L g tg ob (az) (lwS wE wM) ctrl eb ew sr k
      wE wM (((2 * m + pass) * nW + k) * tSize) T z) (cb + k * laM (wE + wM) W)
      (cb + k * laM (wE + wM) W + laM (wE + wM) W - (cb + k * laM (wE + wM) W)) 0)
      cb (cb + k * laM (wE + wM) W) := by
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  have e3 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  have hsc : sr + P * (L + 1) ≤ cb := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have htc : tg + P * (L + 1) ≤ cb := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  unfold lrQN
  refine bandFrame_setRegN_on (bandFrame_setRegN_on ?_ tg (P * L) _ (Or.inl (by omega)) ?_)
    _ _ (fun _ ↦ 0) (Or.inr le_rfl) (fun _ _ _ ↦ rfl)
  · unfold lwClrN
    exact ((bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega))).comp
      (bandFrame_setRegN _ _ 0 _ _ (Or.inl (by omega)))).comp
      (bandFrame_setRegN _ _ 1 _ _ (Or.inl (by omega)))
  · intro x y hxy
    beta_reduce
    rw [getRegN_congr (fun j hj ↦ hxy (tg + j) (Or.inl (by omega))),
      getRegN_congr (y := y) (fun j hj ↦ hxy (eb + ew * wE + j) (Or.inl (by omega))),
      vw_congr (y := y) hP hg (le_of_lt hgL) (fun q h1 h2 ↦ hxy q (Or.inl (by omega)))]

/-- ★★ the pass: the source folded, the windows' rows by `margLoop`, the source unfolded -/
theorem mr_chain (Y : MRLay dim W P g L pb wb ob tg sr az eb ew nW wE wM ctrl cb)
    (Cf Cu : BaseCom dim) (Cm : Nat → BaseCom dim)
    (hf : PairAction Cf (fun z ↦ clrFoldN g L P sr ob z)
      (fun z ↦ word dim (rwFoldN g L sr P (P - 1) (clrFoldN g L P sr ob z))))
    (hC : ∀ k, k < nW → MargAction (Cm k)
      (lwPreN P L ob (az) (lwS wE wM) ctrl (cb + k * laM (wE + wM) W)
        (laM (wE + wM) W))
      (restWires dim (gapWires dim (cb + k * laM (wE + wM) W)
        (cb + k * laM (wE + wM) W + laM (wE + wM) W)))
      (fun z ↦ setRegN (lrQN P L g tg ob (az) (lwS wE wM) ctrl eb ew sr k wE wM
        (((2 * m + pass) * nW + k) * tSize) T z) (cb + k * laM (wE + wM) W)
        (cb + k * laM (wE + wM) W + laM (wE + wM) W - (cb + k * laM (wE + wM) W)) 0))
    (hu : PairAction Cu (fun z ↦ rwFoldN g L sr P (P - 1) (clrFoldN g L P sr ob z))
      (fun z ↦ word dim (clrFoldN g L P sr ob z)))
    (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + nW * laM (wE + wM) W)))
      (c_eval (Com.useq Cf (Com.useq ((List.range nW).foldl (fun a k ↦ Com.useq a (Cm k))
        Com.cskip) Cu))
        (wordKet dim (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)) α *
          (wordKet dim (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W))
            α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (mrQN T P g L pb wb ob tg sr az (lwS wE wM) ctrl
          (eb + ew * wE) m pass nW tSize wE wM z) cb (cb + nW * laM (wE + wM) W - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (mrQN T P g L pb wb ob tg sr az (lwS wE wM) ctrl
          (eb + ew * wE) m pass nW tSize wE wM z) cb (cb + nW * laM (wE + wM) W - cb) 0) α)ᴴ := by
  have Gm := mr_geom Y
  have ⟨hwE, hwM, hP, hg, hgL, hL2, hpw, hwo, hoz, hze, hec, hcc, hcbd, hts⟩ := Y
  have e : P * (L + 1) = P * L + P := by ring
  have hsc : sr + P * (L + 1) ≤ cb := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have : L + 1 ≤ P * (L + 1) := Nat.le_mul_of_pos_left _ hP
  -- the fold
  have s1 : c_eval Cf (wordKet dim (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb
      (nW * laM (wE + wM) W)) α * (wordKet dim (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb
        (nW * laM (wE + wM) W)) α)ᴴ) =
      wordKet dim (fun z ↦ mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb
        (nW * laM (wE + wM) W) (eb + ew * wE) m pass nW tSize wE wM 0 z) α *
      (wordKet dim (fun z ↦ mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb
        (nW * laM (wE + wM) W) (eb + ew * wE) m pass nW tSize wE wM 0 z) α)ᴴ := by
    have h := (MargAction.of_pair hf).on_wordKet (by simp)
      (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)) α
      (fun z hz ↦ ⟨mrPre_lt Y hz, mr_pre_clr Y z⟩) (fun _ _ w' hw' ↦ by simp at hw')
    rw [forgetRest_nil] at h
    rw [h]
    have hfun : (fun z ↦ rwFoldN g L sr P (P - 1) (clrFoldN g L P sr ob
        (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) z))) =
        (fun z ↦ mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
          (eb + ew * wE) m pass nW tSize wE wM 0 z) :=
      funext (fun z ↦ by rw [mr_st0 Y z, mr_pre_clr Y z]; rfl)
    rw [hfun]
  -- the windows
  have s2 := margLoop Cm
    (fun k ↦ lwPreN P L ob (az) (lwS wE wM) ctrl (cb + k * laM (wE + wM) W)
      (laM (wE + wM) W))
    (fun k z ↦ setRegN (lrQN P L g tg ob (az) (lwS wE wM) ctrl eb ew sr k wE wM
      (((2 * m + pass) * nW + k) * tSize) T z) (cb + k * laM (wE + wM) W)
      (cb + k * laM (wE + wM) W + laM (wE + wM) W - (cb + k * laM (wE + wM) W)) 0)
    (fun k z ↦ mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (eb + ew * wE) m pass nW tSize wE wM k z) nW hcbd hC (fun k hk ↦ mr_fI Y hk)
    (fun k hk ↦ mr_fO Y hk)
    (fun k hk x _ _ w h1 h2 ↦ by
      show (setRegN _ (cb + k * laM (wE + wM) W) _ 0).testBit w = false
      rw [testBit_setRegN_in h1 (by omega), Nat.zero_testBit])
    (fun k hk z hz ↦ ⟨mr_lt Y k hz, mr_adm Y hk z⟩) (fun k hk z ↦ (mr_step Y hk z).symm) α
  have hfin : (fun z ↦ mrStN T P g L pb wb ob tg sr az (lwS wE wM) ctrl cb
      (nW * laM (wE + wM) W) (eb + ew * wE) m pass nW tSize wE wM nW z) =
      (fun z ↦ rwFoldN g L sr P (P - 1) (clrFoldN g L P sr ob (mrWN T P g L pb wb ob tg sr az
        (lwS wE wM) ctrl cb (nW * laM (wE + wM) W) (eb + ew * wE) m pass nW tSize wE wM
          z))) := funext (fun z ↦ mr_fin Y z)
  beta_reduce at s2
  rw [hfin] at s2
  -- the unfold
  have hρ := c_eval_posSemidef ((List.range nW).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip)
    (c_eval_posSemidef Cf (wordKet_posSemidef dim
      (mrPreN P L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W)) α))
  rw [s1] at hρ
  have s3 := PairAction.afterImg hu (gapRest_lt hcbd) (fun v hv ↦ (mem_gapRest hcbd v).mp hv)
    (((bandFrame_setRegN (sr + P * L) P 0 cb (cb + nW * laM (wE + wM) W)
      (Or.inl (by omega))).comp (bandFrame_setRegN ob (L - g + 2) 0 cb
        (cb + nW * laM (wE + wM) W) (Or.inl (by omega)))).comp
      (bandFrame_rwFold (le_of_lt hgL) le_rfl (Or.inl hsc)))
    ((bandFrame_setRegN (sr + P * L) P 0 cb (cb + nW * laM (wE + wM) W)
      (Or.inl (by omega))).comp (bandFrame_setRegN ob (L - g + 2) 0 cb
        (cb + nW * laM (wE + wM) W) (Or.inl (by omega))))
    (fun y hy ↦ rwFoldN_lt Gm (clrFoldN_lt Gm hy) (P - 1) (by omega))
    (fun y hy ↦ clrFoldN_lt Gm hy) _ hρ α _ (fun z hz ↦ mrW_lt Y hz) s2
  rw [c_eval_useq, c_eval_useq, s1, s3]
  simp only [mr_out Y]

end MRSteps

end GERunway

#verify_clean GERunway.mr_adm
#verify_clean GERunway.mr_vw
#verify_clean GERunway.mr_step
#verify_clean GERunway.mr_chain
