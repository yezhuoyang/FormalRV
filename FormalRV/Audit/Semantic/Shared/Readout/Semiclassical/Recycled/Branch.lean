import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Word
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Kernel
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.Semantic.Shared.FullState.Top.Amplitudes

/-!
# One record branch of a recycled-window phase estimation

After `p` exponent bits are read, with the multiplications' records forgotten, the state is a sum
over the record words `r < 2^p` of pure branches `qpePhi … p r`: each superposes the prepared
coset indices and the exponent's first `p` bits, the registers given by `regsF`, with the
amplitude `semiAmp`: the preparations' `hadS(Pcm)²` and, per read bit `p`, the window Hadamard's
`√2/2` and the semiclassical stage's factor `stageAmp (p mod nA) e_p y`, `y` the record word of
`p`'s exponent register (`recWord`).

`qpe_window_read`: the readout of a window of `w` bits (`qpeRead`), after the window's Hadamards
and multiplication, splits branch `r` into the branches `r + 2^p·b` of the longer exponent, one
per outcome word `b < 2^w`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.Audit.Shared.Runway (ixSet)
open FormalRV.Audit.Shared.FullState (hadS)
open FormalRV.Audit.Shared.WordContract (word Vec)
open FormalRV.QParamSpec.QftInv (tb_band)
open Matrix

/-! ## The amplitudes -/

/-- The rotation angles of a stage: `−π/2^(1+t)`, the lowering's `Rz q d` at `d = 1 + t`. -/
noncomputable def qpeAngle (t : Nat) : ℝ := -(Real.pi / (2 : ℝ) ^ (1 + t))

/-- The record word of bit `p`'s register: the first register's records below `nA`, the
second's (the records from `nA` on) above. -/
def recWord (nA p r : Nat) : Nat := if p < nA then r else r / 2 ^ nA

/-- What read bit `p` contributes for the data bit `b` and the records `r`: the window's
Hadamard and the semiclassical stage of `p`'s register. -/
noncomputable def semiBit (nA p : Nat) (b : Bool) (r : Nat) : ℂ :=
  (Real.sqrt 2 / 2 : ℂ) * stageAmp (p % nA) b (recWord nA p r)

/-- The amplitude after `pm` read bits: the preparations' and the read bits'. -/
noncomputable def semiAmp (Pcm nA pm r : Nat) (x : (Nat × Nat) × Nat) : ℂ :=
  hadS Pcm * hadS Pcm * ∏ p ∈ Finset.range pm, semiBit nA p (x.2.testBit p) r

/-- The rotations' phase of a stage, its guards read from the records just below it, is the
semiclassical kernel's. -/
theorem rotW_eq_rotPhase (j y : Nat) (guard : Nat → Bool)
    (hg : ∀ t < j, guard t = y.testBit (j - 1 - t)) :
    rotW j qpeAngle guard = rotPhase j y := by
  unfold rotW rotPhase
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl (fun t ht ↦ ?_)
  have ht' := Finset.mem_range.mp ht
  rw [hg (j - 1 - t) (by omega), show j - 1 - (j - 1 - t) = t by omega]
  have e : 1 + (j - 1 - t) = j - t := by omega
  simp only [qpeAngle, e]

/-- `semiBit` reads the records at and below its bit only. -/
theorem semiBit_low (nA p : Nat) (b : Bool) (r r' : Nat) (hp : p < 2 * nA)
    (h : ∀ j ≤ p, r.testBit j = r'.testBit j) : semiBit nA p b r = semiBit nA p b r' := by
  have hw : recWord nA p r % 2 ^ (p % nA + 1) = recWord nA p r' % 2 ^ (p % nA + 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < p % nA + 1
    · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
      unfold recWord
      by_cases hpn : p < nA
      · rw [ite_eq_left hpn, ite_eq_left hpn]
        rw [Nat.mod_eq_of_lt hpn] at hi
        exact h i (by omega)
      · rw [ite_eq_right hpn, ite_eq_right hpn, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        have hm : p % nA = p - nA := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm] at hi
        exact h _ (by omega)
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
  unfold semiBit stageAmp
  rw [hw]

/-- **A readout stage's factor, with the window's Hadamard, is `semiBit`**: stage `p` of a
window rotates by the records `p − 1 − t`, `t < p mod nA`, and writes record `p`. -/
theorem stage_semiBit (nA p : Nat) (a : Bool) (r' : Nat) (hnA : 0 < nA) (hp : p < 2 * nA) :
    (Real.sqrt 2 / 2 : ℂ) * stageFactor (p % nA) qpeAngle (fun t ↦ r'.testBit (p - 1 - t))
        (r'.testBit p) a = semiBit nA p a r' := by
  have hy : ∀ t < p % nA, r'.testBit (p - 1 - t) =
      (recWord nA p r').testBit (p % nA - 1 - t) := by
    intro t ht
    unfold recWord
    by_cases hpn : p < nA
    · rw [ite_eq_left hpn, Nat.mod_eq_of_lt hpn]
    · rw [ite_eq_right hpn, Nat.testBit_div_two_pow]
      have hm : p % nA = p - nA := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm] at ht ⊢
      congr 1
      omega
  have hb : r'.testBit p = (recWord nA p r').testBit (p % nA) := by
    unfold recWord
    by_cases hpn : p < nA
    · rw [ite_eq_left hpn, Nat.mod_eq_of_lt hpn]
    · rw [ite_eq_right hpn, Nat.testBit_div_two_pow]
      have hm : p % nA = p - nA := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      congr 1
      omega
  unfold semiBit stageAmp stageFactor
  rw [rotW_eq_rotPhase (p % nA) (recWord nA p r') _ hy, hb, ← stage_phase]

/-! ## The branches and the readout -/

/-- The branch of the records `r` after `p` read bits. -/
noncomputable def qpePhi (dim K p1 p2 PL xw wE R0 nE : Nat)
    (regsF : (Nat × Nat) × Nat → Nat × Nat) (Pcm nA p r : Nat) : Vec dim :=
  ∑ x ∈ ixSet Pcm p, semiAmp Pcm nA p r x •
    word dim (qpeWord K p1 p2 PL xw wE R0 nE (regsF x) 0 r)

/-- The readout of the `w` bits from read position `p`: stage `i` reads window wire `xw + i`
into record `R0 + p + i` after the `(p + i) mod nA` rotations guarded by the records just below
it. -/
noncomputable def qpeRead (dim xw R0 nA p w : Nat) : BaseCom dim :=
  windowCells dim w (fun i ↦ xw + i) (fun i ↦ R0 + p + i) (fun i ↦ (p + i) % nA)
    (fun i t ↦ R0 + p + i - (1 + t)) (fun _ ↦ qpeAngle)

/-- The guards stage `i` reads on the branch `r` under the window's outcome word `b`. -/
def qpeGuard (p r : Nat) (i b t : Nat) : Bool :=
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

/-- **The read bits' amplitude after one more window**: the window's Hadamards and stages
extend the product over the read bits. -/
theorem semiAmp_step (Pcm nA p w r b a : Nat) (x : (Nat × Nat) × Nat) (hnA : 0 < nA)
    (h2 : p + w ≤ 2 * nA) (hr : r < 2 ^ p) (hx : x.2 < 2 ^ p) :
    semiAmp Pcm nA p r x * hadS w *
        windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ qpeAngle) (qpeGuard p r) b
          (fun i ↦ a.testBit i) =
      semiAmp Pcm nA (p + w) (r + 2 ^ p * b) (x.1, x.2 + 2 ^ p * a) := by
  have e1 : ∏ j ∈ Finset.range p, semiBit nA j ((x.2 + 2 ^ p * a).testBit j) (r + 2 ^ p * b) =
      ∏ j ∈ Finset.range p, semiBit nA j (x.2.testBit j) r := by
    refine Finset.prod_congr rfl (fun j hj ↦ ?_)
    have hj' := Finset.mem_range.mp hj
    rw [testBit_add_two_pow_lt x.2 p j hj' a]
    exact semiBit_low nA j _ _ _ (by omega)
      (fun i hi ↦ testBit_add_two_pow_lt r p i (by omega) b)
  have e2 : hadS w * windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ qpeAngle) (qpeGuard p r) b
      (fun i ↦ a.testBit i) =
      ∏ i ∈ Finset.range w, semiBit nA (p + i) ((x.2 + 2 ^ p * a).testBit (p + i))
        (r + 2 ^ p * b) := by
    unfold windowFactor
    rw [FullState.hadS, ← Finset.card_range w, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i hi ↦ ?_)
    have hi' := Finset.mem_range.mp hi
    have ha : (x.2 + 2 ^ p * a).testBit (p + i) = a.testBit i := by
      rw [tb_band x.2 a p (p + i) hx, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have hb : b.testBit i = (r + 2 ^ p * b).testBit (p + i) := by
      rw [tb_band r b p (p + i) hr, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [ha, hb, stageFactor_congr _ _ _ (fun t ↦ (r + 2 ^ p * b).testBit (p + i - 1 - t)) _ _
      (fun t ht ↦ by
        have ht' : t < (p + i) % nA := ht
        have := Nat.mod_le (p + i) nA
        simp only [qpeGuard, ite_eq_left (show t < p + i by omega)])]
    exact stage_semiBit nA (p + i) (a.testBit i) (r + 2 ^ p * b) hnA (by omega)
  unfold semiAmp
  simp only
  rw [Finset.prod_range_add, e1, ← e2]
  ring

section Read

variable {K p1 p2 PL xw wE R0 nE : Nat}

/-- **The readout on one record branch**: after the window's Hadamards and multiplication,
branch `r` holds the words of the exponent extended by the window's bits `a`; the readout leaves
one branch per outcome word `b`, the branch `r + 2^p·b` of the longer exponent. -/
theorem qpe_window_read {dim : Nat} (L : QPELayout p1 p2 PL xw wE R0 nE)
    (regsF : (Nat × Nat) × Nat → Nat × Nat) (Pcm nA p w r : Nat)
    (hnA : 0 < nA) (hwE : w ≤ wE) (hpn : p + w ≤ nE) (h2 : p + w ≤ 2 * nA)
    (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (hr : r < 2 ^ p) :
    c_eval (qpeRead dim xw R0 nA p w)
        ((∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (semiAmp Pcm nA p r y.1 * hadS w) •
            word dim (qpeWord K p1 p2 PL xw wE R0 nE (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2 r)) *
          (∑ y ∈ ixSet Pcm p ×ˢ Finset.range (2 ^ w), (semiAmp Pcm nA p r y.1 * hadS w) •
            word dim (qpeWord K p1 p2 PL xw wE R0 nE (regsF (y.1.1, y.1.2 + 2 ^ p * y.2))
            y.2 r))ᴴ) =
      ∑ b ∈ Finset.range (2 ^ w),
        qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA (p + w) (r + 2 ^ p * b) *
          (qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA (p + w) (r + 2 ^ p * b))ᴴ := by
  have hdx := L.dxR
  set S := ixSet Pcm p ×ˢ Finset.range (2 ^ w) with hS
  set α : ((Nat × Nat) × Nat) × Nat → ℂ := fun y ↦ semiAmp Pcm nA p r y.1 * hadS w with hα
  set F : ((Nat × Nat) × Nat) × Nat → Nat → Bool := fun y ↦
    (qpeWord K p1 p2 PL xw wE R0 nE (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2 r).testBit with hF
  have hmem : ∀ y ∈ S, y.1.2 < 2 ^ p ∧ y.2 < 2 ^ w := by
    intro y hy
    simp only [hS, ixSet, Finset.mem_product, Finset.mem_range] at hy
    exact ⟨hy.1.2, hy.2⟩
  have hsup : (∑ y ∈ S, α y • word dim (qpeWord K p1 p2 PL xw wE R0 nE
      (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2 r)) *
      (∑ y ∈ S, α y • word dim (qpeWord K p1 p2 PL xw wE R0 nE
        (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) y.2 r))ᴴ =
      FormalRV.Shor.ProgramAdapters.CircPairRail.superOf dim S α F :=
    (superOf_eq_outer dim S α F).symm
  rw [hsup, qpeRead, windowCells_superOf dim _ _ _ _ _ (fun i b t ↦ qpeGuard p r i b t) S α F w
    (fun i hi ↦ by omega) (fun i hi ↦ by omega) (fun i hi ↦ by omega)
    (fun i hi t ht ↦ by omega)
    (fun i hi b y _ ↦ qpe_read_fresh L _ w p y.2 r b i hi hwE hr hpn)
    (fun i hi b y _ t ht ↦ by
      have ht' : t < (p + i) % nA := ht
      have := Nat.mod_le (p + i) nA
      show _ = qpeGuard p r i b t
      rw [show R0 + p + i - (1 + t) = R0 + (p + i - 1 - t) by omega,
        qpe_read_guard L _ w p y.2 r b i (p + i - 1 - t) hi hwE hr hpn (by omega), qpeGuard,
        ite_eq_left (by omega)])
    (fun i hi b b' hbb ↦ by
      funext t
      show qpeGuard p r i b t = qpeGuard p r i b' t
      unfold qpeGuard
      by_cases ht : t < p + i
      · rw [ite_eq_left ht, ite_eq_left ht, tb_band r b p _ hr, tb_band r b' p _ hr]
        split_ifs with h
        · rfl
        · exact hbb _ (by omega)
      · rw [ite_eq_right ht, ite_eq_right ht])]
  refine Finset.sum_congr rfl (fun b hb ↦ ?_)
  have hb' := Finset.mem_range.mp hb
  rw [superOf_eq_outer]
  have hv : ∑ y ∈ S, (α y * windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ qpeAngle)
        (fun i b t ↦ qpeGuard p r i b t) b
        (fun i ↦ windowOut (fun i ↦ xw + i) (fun i ↦ R0 + p + i) i b (F y) (xw + i))) •
        f_to_vec dim (windowOut (fun i ↦ xw + i) (fun i ↦ R0 + p + i) w b (F y)) =
      qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA (p + w) (r + 2 ^ p * b) := by
    unfold qpePhi
    rw [← ix_extend_sum Pcm p w]
    refine Finset.sum_congr rfl (fun y hy ↦ ?_)
    obtain ⟨hy1, hy2⟩ := hmem y hy
    have hlab := qpeWord_readOut (K := K) L (regsF (y.1.1, y.1.2 + 2 ^ p * y.2)) w p y.2 r b hwE
      hy2 hr hb' hpn
    have hfac : windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ qpeAngle)
        (fun i b t ↦ qpeGuard p r i b t) b
        (fun i ↦ windowOut (fun i ↦ xw + i) (fun i ↦ R0 + p + i) i b (F y) (xw + i)) =
        windowFactor w (fun i ↦ (p + i) % nA) (fun _ ↦ qpeAngle) (qpeGuard p r) b
          (fun i ↦ y.2.testBit i) := by
      unfold windowFactor
      refine Finset.prod_congr rfl (fun i hi ↦ ?_)
      beta_reduce
      rw [hF]
      beta_reduce
      rw [qpe_read_data L _ w p y.2 r b i (Finset.mem_range.mp hi) hwE hpn]
    simp only [hF] at hfac ⊢
    rw [hfac, hlab, hα]
    simp only
    rw [semiAmp_step Pcm nA p w r b y.2 y.1 hnA h2 hr hy1]
    rfl
  rw [hv]

end Read

#verify_clean rotW_eq_rotPhase
#verify_clean semiBit_low
#verify_clean stage_semiBit
#verify_clean ix_extend_sum
#verify_clean semiAmp_step
#verify_clean qpe_window_read

end FormalRV.Audit.Shared.Semiclassical
