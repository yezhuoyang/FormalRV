import FormalRV.Audit.CainXu2026.Semantic.FullState.Readout.IQFT
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.Positions
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.UnlookPhaseupRow

/-!
# Cain–Xu `cxPhaseFixup`: the read sweep, corrections and parsed row

This module proves the full-state row of `cxPhaseFixup`, the phase fixup of Cain–Xu's unlookup. It
defines one read (`rdCell`: Hadamard on the position, then measure it into the record) and the read
sweep (`reads`, `reads_pair`), the corrections (`crX`, `corrsX`, `corrsX_pair`) and the phase
product `wprod`, and proves `pf_pair`, the body on a basis pair. It then reads the body as a
measuring row from its calls' rows (`pf_margAction`), states the parsed spec with its values at
GE2021's table, decodes the `requires` (`pf_geom`), gives the output word (`pfQ_eq`) and the
lowering (`pf_lower`), and proves `pf_parsedCall`, the parsed call and its row. `Unlookup` builds on
it.
-/

set_option autoImplicit false

/-! ## `cxPhaseFixup`'s channel: the read sweep

CainXu's phase fixup measures every position first (the read sweep), then computes both power
products, then applies the corrections. On a basis pair, the read sweep is a signed sum over
the measured bitmask `s`: position `i` and record `cb + i` both carry bit `i` of `s`. -/

namespace FormalRV.Audit.CainXu2026.CxFixup

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec.Hoare (writeCell_pair_clean)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf embedU_H_outer)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open Matrix

variable {dim : Nat}

/-- one read: Hadamard on the position, then measure it into the record -/
noncomputable def rdCell (dim q r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H q)) (writeCell dim q r)

/-- the sign a measured value `v` picks up on a wire whose label is `x` -/
def sgnB (x v : Bool) : ℂ := if v && x then -1 else 1

theorem rdCell_pair (q r : Nat) (hq : q < dim) (hr : r < dim) (hqr : q ≠ r) (a b : Nat → Bool)
    (ha : a r = false) (hb : b r = false) :
    c_eval (rdCell dim q r) (outerOf dim a b) =
      ∑ y ∈ Finset.range 2, ((1 / 2 : ℂ) * (sgnB (a q) (y.testBit 0) * sgnB (b q) (y.testBit 0)))
        • outerOf dim (update (update a q (y.testBit 0)) r (y.testBit 0))
          (update (update b q (y.testBit 0)) r (y.testBit 0)) := by
  show c_eval (writeCell dim q r) (c_eval (Com.embedU (BaseUCom.H q)) _) = _
  rw [embedU_H_outer dim q hq a b]
  simp only [c_eval_add, c_eval_smul]
  rw [writeCell_pair_clean dim q r hq hr _ _ (by simp [update, Ne.symm hqr, ha])
      (by simp [update, Ne.symm hqr, hb]),
    writeCell_pair_clean dim q r hq hr _ _ (by simp [update, Ne.symm hqr, ha])
      (by simp [update, Ne.symm hqr, hb]),
    writeCell_pair_clean dim q r hq hr _ _ (by simp [update, Ne.symm hqr, ha])
      (by simp [update, Ne.symm hqr, hb]),
    writeCell_pair_clean dim q r hq hr _ _ (by simp [update, Ne.symm hqr, ha])
      (by simp [update, Ne.symm hqr, hb])]
  simp only [update_eq, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
    zero_smul, smul_zero, add_zero, zero_add, one_smul]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [show (0 : Nat).testBit 0 = false from rfl, show (1 : Nat).testBit 0 = true from rfl,
    sgnB, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false]
  congr 1
  · congr 1; ring
  · congr 1; split_ifs <;> ring

/-! ### The sweep -/

section Sweep

variable (pos : Nat → Nat) (cb : Nat)

noncomputable def reads (dim : Nat) (n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc i ↦ Com.useq acc (rdCell dim (pos i) (cb + i))) Com.cskip

/-- the labels after measuring bitmask `s` on the first `n` reads -/
def setS (f : Nat → Bool) (s : Nat) : Nat → Nat → Bool
  | 0 => f
  | n + 1 => update (update (setS f s n) (pos n) (s.testBit n)) (cb + n) (s.testBit n)

/-- the sign of measuring bitmask `s` on the first `n` reads -/
def sgnS (f : Nat → Bool) (s : Nat) : Nat → ℂ
  | 0 => 1
  | n + 1 => sgnS f s n * sgnB (f (pos n)) (s.testBit n)

theorem setS_off (f : Nat → Bool) (s : Nat) :
    ∀ n w, (∀ i, i < n → w ≠ pos i ∧ w ≠ cb + i) → setS pos cb f s n w = f w
  | 0, _, _ => rfl
  | n + 1, w, h => by
    simp only [setS]
    rw [update_neq _ _ _ _ (h n (by omega)).2, update_neq _ _ _ _ (h n (by omega)).1,
      setS_off f s n w (fun i hi ↦ h i (by omega))]

theorem setS_congr (f : Nat → Bool) (s s' : Nat) :
    ∀ n, (∀ i, i < n → s.testBit i = s'.testBit i) → setS pos cb f s n = setS pos cb f s' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [setS]
    rw [setS_congr f s s' n (fun i hi ↦ h i (by omega)), h n (by omega)]

theorem sgnS_congr (f : Nat → Bool) (s s' : Nat) :
    ∀ n, (∀ i, i < n → s.testBit i = s'.testBit i) → sgnS pos f s n = sgnS pos f s' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sgnS]
    rw [sgnS_congr f s s' n (fun i hi ↦ h i (by omega)), h n (by omega)]

/-- appending one measured bit above a bitmask -/
theorem testBit_top {n s y : Nat} (hs : s < 2 ^ n) (hy : y < 2) (i : Nat) :
    (s + 2 ^ n * y).testBit i
      = if i < n then s.testBit i else if i = n then y.testBit 0 else false := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hs]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (by
      have : 1 ≤ i - n := by omega
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (i - n) := Nat.pow_le_pow_right (by decide) this))]

/-- the read sweep on a basis pair with clear records -/
theorem reads_pair (N : Nat) (hpos : ∀ i, i < N → pos i < dim) (hcb : cb + N ≤ dim)
    (hinj : ∀ i, i < N → ∀ j, j < N → pos i = pos j → i = j)
    (hsep : ∀ i, i < N → ∀ j, j < N → pos i ≠ cb + j)
    (f g : Nat → Bool) (hf : ∀ i, i < N → f (cb + i) = false)
    (hg : ∀ i, i < N → g (cb + i) = false) :
    ∀ n, n ≤ N → c_eval (reads pos cb dim n) (outerOf dim f g) =
      ∑ s ∈ Finset.range (2 ^ n), ((1 / 2 : ℂ) ^ n * (sgnS pos f s n * sgnS pos g s n))
        • outerOf dim (setS pos cb f s n) (setS pos cb g s n)
  | 0, _ => by simp [reads, setS, sgnS]
  | n + 1, hn => by
    have ih := reads_pair N hpos hcb hinj hsep f g hf hg n (by omega)
    have hoff : ∀ (h : Nat → Bool) s w, (∀ i, i < n → w ≠ pos i ∧ w ≠ cb + i) →
        setS pos cb h s n w = h w := fun h s w hw ↦ setS_off pos cb h s n w hw
    have hrec : ∀ i, i < n → cb + n ≠ pos i ∧ cb + n ≠ cb + i := fun i hi ↦
      ⟨fun he ↦ hsep i (by omega) n (by omega) he.symm, by omega⟩
    have hposn : ∀ i, i < n → pos n ≠ pos i ∧ pos n ≠ cb + i := fun i hi ↦
      ⟨fun he ↦ by have := hinj n (by omega) i (by omega) he; omega,
        hsep n (by omega) i (by omega)⟩
    have hsplit : reads pos cb dim (n + 1)
        = Com.useq (reads pos cb dim n) (rdCell dim (pos n) (cb + n)) := by
      simp only [reads, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsplit]
    show c_eval (rdCell dim (pos n) (cb + n)) (c_eval (reads pos cb dim n) _) = _
    rw [ih, c_eval_finset_sum, show 2 ^ (n + 1) = 2 ^ n * 2 by ring,
      ← FormalRV.Audit.SharedGadgets.IQFT.sum_split (2 ^ n) _ 2]
    refine Finset.sum_congr rfl (fun s hs ↦ ?_)
    have hs := Finset.mem_range.mp hs
    rw [c_eval_smul, rdCell_pair (pos n) (cb + n) (hpos n (by omega)) (by omega)
        (hsep n (by omega) n (by omega)) _ _ ((hoff f s _ hrec).trans (hf n (by omega)))
        ((hoff g s _ hrec).trans (hg n (by omega))), Finset.smul_sum]
    refine Finset.sum_congr rfl (fun y hy ↦ ?_)
    have hy := Finset.mem_range.mp hy
    have hlow : ∀ i, i < n → (s + 2 ^ n * y).testBit i = s.testBit i := fun i hi ↦ by
      rw [testBit_top hs hy, ite_eq_left hi]
    have htop : (s + 2 ^ n * y).testBit n = y.testBit 0 := by
      rw [testBit_top hs hy, ite_eq_right (by omega), ite_eq_left rfl]
    rw [smul_smul]
    simp only [setS, sgnS, htop, setS_congr pos cb _ (s + 2 ^ n * y) s n hlow,
      sgnS_congr pos _ (s + 2 ^ n * y) s n hlow, hoff f s _ hposn, hoff g s _ hposn]
    congr 1
    ring

end Sweep

end FormalRV.Audit.CainXu2026.CxFixup

/-! ## `cxPhaseFixup`'s channel: corrections, and the whole body on a basis pair

After the read sweep, a word-map row (the two power products) acts branch by branch. One
parity-phase command then multiplies each measured branch by the masked phases of its set bits,
and the correction sweep clears the positions. On admitted inputs, each position bit is the
parity of its masked phase, so every branch's sign cancels. What remains is GE2021's
release-loop form: `(1/2)^W • mix(records)`. -/

namespace FormalRV.Audit.CainXu2026.CxFixup

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec.Hoare (xConj_outerOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf cif_pair_channel cifKappa cifSem
  embedU_X_pair)
open FormalRV.QParamSpec.Basis (mix mix_nil mix_cons mix_append mix_add)
open Matrix

variable {dim : Nat}

section Corr

variable (pos : Nat → Nat) (cb : Nat)

/-- one correction: when record `r` reads 1, a flip of the position -/
noncomputable def crX (q r : Nat) : BaseCom dim :=
  Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip

noncomputable def corrsX (dim : Nat) (n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc i ↦ Com.useq acc (crX (pos i) (cb + i))) Com.cskip

/-- the first `n` positions cleared -/
def clrP (a : Nat → Bool) : Nat → Nat → Bool
  | 0 => a
  | n + 1 => update (clrP a n) (pos n) false

/-- the first `n` records set to the bits of `s` -/
def recS (a : Nat → Bool) (s : Nat) : Nat → Nat → Bool
  | 0 => a
  | n + 1 => update (recS a s n) (cb + n) (s.testBit n)

/-- the phases of the set bits of `s` among the first `n` corrections -/
noncomputable def wprod (ω : Nat → (Nat → Bool) → ℂ) (a b : Nat → Bool) (s : Nat) : Nat → ℂ
  | 0 => 1
  | n + 1 => wprod ω a b s n * (if s.testBit n then ω n a * star (ω n b) else 1)

theorem clrP_off (a : Nat → Bool) :
    ∀ n w, (∀ i, i < n → w ≠ pos i) → clrP pos a n w = a w
  | 0, _, _ => rfl
  | n + 1, w, h => by
    simp only [clrP]
    rw [update_neq _ _ _ _ (h n (by omega)), clrP_off a n w (fun i hi ↦ h i (by omega))]

theorem recS_off (a : Nat → Bool) (s : Nat) :
    ∀ n w, (∀ i, i < n → w ≠ cb + i) → recS cb a s n w = a w
  | 0, _, _ => rfl
  | n + 1, w, h => by
    simp only [recS]
    rw [update_neq _ _ _ _ (h n (by omega)), recS_off a s n w (fun i hi ↦ h i (by omega))]

theorem clrP_update (a : Nat → Bool) (w : Nat) (v : Bool) :
    ∀ n, (∀ i, i < n → w ≠ pos i) → clrP pos (update a w v) n = update (clrP pos a n) w v
  | 0, _ => rfl
  | n + 1, h => by
    simp only [clrP]
    rw [clrP_update a w v n (fun i hi ↦ h i (by omega)),
      update_comm _ _ _ _ _ (h n (by omega))]

theorem recS_update (a : Nat → Bool) (s w : Nat) (v : Bool) :
    ∀ n, (∀ i, i < n → w ≠ cb + i) → recS cb (update a w v) s n = update (recS cb a s n) w v
  | 0, _ => rfl
  | n + 1, h => by
    simp only [recS]
    rw [recS_update a s w v n (fun i hi ↦ h i (by omega)),
      update_comm _ _ _ _ _ (h n (by omega))]

theorem recS_congr (a : Nat → Bool) (s s' : Nat) :
    ∀ n, (∀ i, i < n → s.testBit i = s'.testBit i) → recS cb a s n = recS cb a s' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [recS]
    rw [recS_congr a s s' n (fun i hi ↦ h i (by omega)), h n (by omega)]

theorem ω_clrP (ω : (Nat → Bool) → ℂ) (N : Nat)
    (hω : ∀ j, j < N → ∀ a v, ω (update a (pos j) v) = ω a) (a : Nat → Bool) :
    ∀ n, n ≤ N → ω (clrP pos a n) = ω a
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [clrP]
    rw [hω n (by omega), ω_clrP ω N hω a n (by omega)]

/-- the correction sweep on a pair whose positions and records both read the bits of `s` -/
theorem corrsX_pair (N : Nat) (hpos : ∀ i, i < N → pos i < dim) (hcb : cb + N ≤ dim)
    (hinj : ∀ i, i < N → ∀ j, j < N → pos i = pos j → i = j)
    (hsep : ∀ i, i < N → ∀ j, j < N → pos i ≠ cb + j)
    (a b : Nat → Bool) (s : Nat)
    (ha : ∀ i, i < N → a (cb + i) = s.testBit i ∧ a (pos i) = s.testBit i)
    (hb : ∀ i, i < N → b (cb + i) = s.testBit i ∧ b (pos i) = s.testBit i) :
    ∀ n, n ≤ N → c_eval (corrsX pos cb dim n) (outerOf dim a b) =
      outerOf dim (clrP pos a n) (clrP pos b n)
  | 0, _ => by simp [corrsX, clrP]
  | n + 1, hn => by
    have ih := corrsX_pair N hpos hcb hinj hsep a b s ha hb n (by omega)
    have hsplit : corrsX pos cb dim (n + 1)
        = Com.useq (corrsX pos cb dim n) (crX (pos n) (cb + n)) := by
      simp only [corrsX, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hoffr : ∀ i, i < n → cb + n ≠ pos i := fun i hi he ↦
      hsep i (by omega) n (by omega) he.symm
    have hoffp : ∀ i, i < n → pos n ≠ pos i := fun i hi he ↦ by
      have := hinj n (by omega) i (by omega) he; omega
    have hra : clrP pos a n (cb + n) = s.testBit n :=
      (clrP_off pos a n _ hoffr).trans (ha n (by omega)).1
    have hrb : clrP pos b n (cb + n) = s.testBit n :=
      (clrP_off pos b n _ hoffr).trans (hb n (by omega)).1
    have hpa : clrP pos a n (pos n) = s.testBit n :=
      (clrP_off pos a n _ hoffp).trans (ha n (by omega)).2
    have hpb : clrP pos b n (pos n) = s.testBit n :=
      (clrP_off pos b n _ hoffp).trans (hb n (by omega)).2
    rw [hsplit]
    show c_eval (crX (pos n) (cb + n)) (c_eval (corrsX pos cb dim n) _) = _
    rw [ih, crX, cif_pair_channel dim (cb + n) (by omega) _ _ _
      (embedU_X_pair dim (pos n) (hpos n (by omega)))]
    simp only [cifKappa, cifSem, hra, hrb, ite_true, clrP]
    cases hsn : s.testBit n
    · have ea : update (clrP pos a n) (pos n) false = clrP pos a n := by
        rw [← hpa.trans hsn]; exact update_self _ _
      have eb : update (clrP pos b n) (pos n) false = clrP pos b n := by
        rw [← hpb.trans hsn]; exact update_self _ _
      simp only [Bool.false_eq_true, ite_false, one_smul, ea, eb]
    · simp only [ite_true, hpa, hpb, hsn, Bool.not_true, one_smul]

end Corr

end FormalRV.Audit.CainXu2026.CxFixup

/-! ## `cxPhaseFixup`'s whole body on a basis pair -/

namespace FormalRV.Audit.CainXu2026.CxFixup

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec.Hoare (xConj_outerOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParamSpec.Basis (mix mix_nil mix_cons mix_append mix_add)
open Matrix

variable {dim : Nat}

section Whole

variable (pos : Nat → Nat) (cb : Nat) (N : Nat)
  (hinj : ∀ i, i < N → ∀ j, j < N → pos i = pos j → i = j)
  (hsep : ∀ i, i < N → ∀ j, j < N → pos i ≠ cb + j)

include hinj hsep in
theorem setS_at (x : Nat → Bool) (s : Nat) :
    ∀ n, n ≤ N → ∀ i, i < n → setS pos cb x s n (pos i) = s.testBit i
      ∧ setS pos cb x s n (cb + i) = s.testBit i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, hn, i, hi => by
    simp only [setS]
    by_cases hin : i = n
    · subst hin
      exact ⟨by rw [update_neq _ _ _ _ (hsep i (by omega) i (by omega)), update_eq],
        update_eq _ _ _⟩
    · have ih := setS_at x s n (by omega) i (by omega)
      refine ⟨?_, ?_⟩
      · rw [update_neq _ _ _ _ (hsep i (by omega) n (by omega)),
          update_neq _ _ _ _ (fun he ↦ hin (hinj i (by omega) n (by omega) he)), ih.1]
      · rw [update_neq _ _ _ _ (by omega),
          update_neq _ _ _ _ (fun he ↦ hsep n (by omega) i (by omega) he.symm), ih.2]

theorem setS_G (G : (Nat → Bool) → (Nat → Bool))
    (hG : ∀ a i v, i < N → G (update a (pos i) v) = update (G a) (pos i) v
      ∧ G (update a (cb + i) v) = update (G a) (cb + i) v) (x : Nat → Bool) (s : Nat) :
    ∀ n, n ≤ N → G (setS pos cb x s n) = setS pos cb (G x) s n
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [setS]
    rw [(hG _ n _ (by omega)).2, (hG _ n _ (by omega)).1, setS_G G hG x s n (by omega)]

theorem adm_setS (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ a i v, i < N → Adm a → Adm (update a (pos i) v) ∧ Adm (update a (cb + i) v))
    (x : Nat → Bool) (hx : Adm x) (s : Nat) : ∀ n, n ≤ N → Adm (setS pos cb x s n)
  | 0, _ => hx
  | n + 1, hn => by
    simp only [setS]
    exact (hAdm _ n _ (by omega) (hAdm _ n _ (by omega)
      (adm_setS Adm hAdm x hx s n (by omega))).1).2

theorem ω_setS (ω : (Nat → Bool) → ℂ)
    (hωp : ∀ j, j < N → ∀ a v, ω (update a (pos j) v) = ω a)
    (hωr : ∀ j, j < N → ∀ a v, ω (update a (cb + j) v) = ω a) (x : Nat → Bool) (s : Nat) :
    ∀ n, n ≤ N → ω (setS pos cb x s n) = ω x
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [setS]
    rw [hωr n (by omega), hωp n (by omega), ω_setS ω hωp hωr x s n (by omega)]

include hinj hsep in
theorem clr_set (x : Nat → Bool) (s : Nat) :
    ∀ n, n ≤ N → clrP pos (setS pos cb x s n) n = recS cb (clrP pos x n) s n
  | 0, _ => rfl
  | n + 1, hn => by
    have hp : ∀ i, i < n → pos n ≠ pos i := fun i hi he ↦ by
      have := hinj n (by omega) i (by omega) he; omega
    have hc : ∀ i, i < n → cb + n ≠ pos i := fun i hi he ↦
      hsep i (by omega) n (by omega) he.symm
    have hpc : ∀ i, i < n → pos n ≠ cb + i := fun i hi ↦ hsep n (by omega) i (by omega)
    simp only [setS, clrP, recS]
    rw [clrP_update pos _ _ _ n hc, clrP_update pos _ _ _ n hp,
      clr_set x s n (by omega), recS_update cb _ s _ _ n hpc,
      update_comm _ (cb + n) (pos n) _ _ (hsep n (by omega) n (by omega)).symm, update_idem]

theorem coef_one (ω : Nat → (Nat → Bool) → ℂ) (A B f g : Nat → Bool) (s : Nat)
    (hA : ∀ i, i < N → ω i A = if f (pos i) then -1 else 1)
    (hB : ∀ i, i < N → ω i B = if g (pos i) then -1 else 1) :
    ∀ n, n ≤ N → sgnS pos f s n * sgnS pos g s n * wprod ω A B s n = 1
  | 0, _ => by simp [sgnS, wprod]
  | n + 1, hn => by
    have ih := coef_one ω A B f g s hA hB n (by omega)
    simp only [sgnS, wprod]
    rw [show sgnS pos f s n * sgnB (f (pos n)) (s.testBit n)
          * (sgnS pos g s n * sgnB (g (pos n)) (s.testBit n))
          * (wprod ω A B s n * (if s.testBit n then ω n A * star (ω n B) else 1))
        = (sgnS pos f s n * sgnS pos g s n * wprod ω A B s n)
          * (sgnB (f (pos n)) (s.testBit n) * sgnB (g (pos n)) (s.testBit n)
            * (if s.testBit n then ω n A * star (ω n B) else 1)) by ring,
      ih, hA n (by omega), hB n (by omega), one_mul]
    cases s.testBit n <;> cases f (pos n) <;> cases g (pos n) <;> simp [sgnB]

/-- a mixture over the first `n` records is the sum over their assignments -/
theorem mix_sum (hcbd : cb + N ≤ dim) :
    ∀ n, n ≤ N → ∀ x y : Nat → Bool, (∀ i, i < n → x (cb + i) = false) →
      (∀ i, i < n → y (cb + i) = false) →
      mix dim ((List.range n).map (fun j ↦ cb + j)) (outerOf dim x y) =
        ∑ s ∈ Finset.range (2 ^ n), outerOf dim (recS cb x s n) (recS cb y s n)
  | 0, _, x, y, _, _ => by simp [mix_nil, recS]
  | n + 1, hn, x, y, hx, hy => by
    have hxn := hx n (by omega)
    have hyn := hy n (by omega)
    have hoff : ∀ i, i < n → cb + n ≠ cb + i := fun i hi ↦ by omega
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, mix_append, mix_cons,
      mix_nil, mix_add, xConj_outerOf dim (cb + n) (by omega), hxn, hyn, Bool.not_false,
      mix_sum hcbd n (by omega) x y (fun i hi ↦ hx i (by omega)) (fun i hi ↦ hy i (by omega)),
      mix_sum hcbd n (by omega) _ _
        (fun i hi ↦ by rw [update_neq _ _ _ _ (by omega)]; exact hx i (by omega))
        (fun i hi ↦ by rw [update_neq _ _ _ _ (by omega)]; exact hy i (by omega)),
      show 2 ^ (n + 1) = 2 ^ n * 2 by ring, ← SharedGadgets.IQFT.sum_split (2 ^ n) _ 2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s hs ↦ ?_)
    have hs := Finset.mem_range.mp hs
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hlow : ∀ y', y' < 2 → ∀ i, i < n → (s + 2 ^ n * y').testBit i = s.testBit i :=
      fun y' hy' i hi ↦ by rw [testBit_top hs hy', ite_eq_left hi]
    have htop : ∀ y', y' < 2 → (s + 2 ^ n * y').testBit n = y'.testBit 0 := fun y' hy' ↦ by
      rw [testBit_top hs hy', ite_eq_right (by omega), ite_eq_left rfl]
    simp only [recS,
      recS_congr cb _ _ s n (hlow 1 (by omega)), htop 1 (by omega),
      show (1 : Nat).testBit 0 = true from rfl,
      Nat.mul_zero, Nat.add_zero, Nat.testBit_lt_two_pow hs]
    have ex : update (recS cb x s n) (cb + n) false = recS cb x s n := by
      rw [← (recS_off cb x s n _ hoff).trans hxn]; exact update_self _ _
    have ey : update (recS cb y s n) (cb + n) false = recS cb y s n := by
      rw [← (recS_off cb y s n _ hoff).trans hyn]; exact update_self _ _
    rw [ex, ey, recS_update cb x s _ _ n hoff, recS_update cb y s _ _ n hoff]

include hinj hsep in
/-- **The phase fixup's body on a basis pair.** Reads, then a word-map row `PP`, then a
command `Q` that signs every pair whose records agree, then the corrections. On admitted inputs
this is GE2021's release-loop form. -/
theorem pf_pair (hpos : ∀ i, i < N → pos i < dim) (hcbd : cb + N ≤ dim)
    (PP : BaseCom dim) (G : (Nat → Bool) → (Nat → Bool)) (Adm : (Nat → Bool) → Prop)
    (hPP : ∀ a b, Adm a → Adm b → c_eval PP (outerOf dim a b) = outerOf dim (G a) (G b))
    (hAdm : ∀ a i v, i < N → Adm a → Adm (update a (pos i) v) ∧ Adm (update a (cb + i) v))
    (hG : ∀ a i v, i < N → G (update a (pos i) v) = update (G a) (pos i) v
      ∧ G (update a (cb + i) v) = update (G a) (cb + i) v)
    (hGrec : ∀ a i, i < N → G a (cb + i) = a (cb + i))
    (Q : BaseCom dim) (Ω : (Nat → Bool) → ℂ)
    (hQ : ∀ a b, (∀ k, k < N → a (cb + k) = b (cb + k)) →
      c_eval Q (outerOf dim a b) = (Ω a * star (Ω b)) • outerOf dim a b)
    (ω : Nat → (Nat → Bool) → ℂ)
    (hΩ : ∀ a b s, (∀ i, i < N → a (cb + i) = s.testBit i) →
      (∀ i, i < N → b (cb + i) = s.testBit i) → Ω a * star (Ω b) = wprod ω a b s N)
    (hωp : ∀ i, i < N → ∀ j, j < N → ∀ a v, ω i (update a (pos j) v) = ω i a)
    (hωr : ∀ i, i < N → ∀ j, j < N → ∀ a v, ω i (update a (cb + j) v) = ω i a)
    (f g : Nat → Bool) (hfA : Adm f) (hgA : Adm g)
    (hf : ∀ i, i < N → f (cb + i) = false) (hg : ∀ i, i < N → g (cb + i) = false)
    (hfv : ∀ i, i < N → ω i (G f) = if f (pos i) then -1 else 1)
    (hgv : ∀ i, i < N → ω i (G g) = if g (pos i) then -1 else 1) :
    c_eval (Com.useq (reads pos cb dim N) (Com.useq PP (Com.useq Q (corrsX pos cb dim N))))
        (outerOf dim f g) =
      (1 / 2 : ℂ) ^ N • mix dim ((List.range N).map (fun j ↦ cb + j))
        (outerOf dim (clrP pos (G f) N) (clrP pos (G g) N)) := by
  have hrecs : ∀ (a : Nat → Bool), (∀ i, i < N → a (cb + i) = false) →
      ∀ i, i < N → clrP pos (G a) N (cb + i) = false := fun a ha i hi ↦ by
    rw [clrP_off pos _ N _ (fun j hj he ↦ hsep j hj i hi he.symm), hGrec a i hi, ha i hi]
  show c_eval (corrsX pos cb dim N) (c_eval Q (c_eval PP (c_eval (reads pos cb dim N) _))) = _
  rw [reads_pair pos cb N hpos hcbd hinj hsep f g hf hg N le_rfl, c_eval_finset_sum,
    c_eval_finset_sum, c_eval_finset_sum, mix_sum cb N hcbd N le_rfl _ _ (hrecs f hf) (hrecs g hg),
    Finset.smul_sum]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  have hfs := adm_setS pos cb N Adm hAdm f hfA s N le_rfl
  have hgs := adm_setS pos cb N Adm hAdm g hgA s N le_rfl
  have hA := setS_at pos cb N hinj hsep (G f) s N le_rfl
  have hB := setS_at pos cb N hinj hsep (G g) s N le_rfl
  rw [c_eval_smul, hPP _ _ hfs hgs, c_eval_smul, setS_G pos cb N G hG f s N le_rfl,
    setS_G pos cb N G hG g s N le_rfl,
    hQ _ _ (fun k hk ↦ (hA k hk).2.trans (hB k hk).2.symm), c_eval_smul, c_eval_smul,
    corrsX_pair pos cb N hpos hcbd hinj hsep _ _ s (fun i hi ↦ (hA i hi).symm)
      (fun i hi ↦ (hB i hi).symm) N le_rfl,
    smul_smul, hΩ _ _ s (fun i hi ↦ (hA i hi).2) (fun i hi ↦ (hB i hi).2),
    clr_set pos cb N hinj hsep (G f) s N le_rfl, clr_set pos cb N hinj hsep (G g) s N le_rfl]
  congr 1
  rw [mul_assoc, coef_one pos N ω _ _ f g s
    (fun i hi ↦ by rw [ω_setS pos cb N (ω i) (hωp i hi) (hωr i hi) _ s N le_rfl, hfv i hi])
    (fun i hi ↦ by rw [ω_setS pos cb N (ω i) (hωp i hi) (hωr i hi) _ s N le_rfl, hgv i hi])
    N le_rfl, mul_one]

end Whole

#verify_clean reads_pair
#verify_clean corrsX_pair
#verify_clean mix_sum
#verify_clean pf_pair

end FormalRV.Audit.CainXu2026.CxFixup

/-! ## `cxPhaseFixup` as a measuring row

The input word is GE2021's unlookup input, with only this gadget's own records `[cb, cb+W)`
clear. The table entry sits on the position wires, and both product bands are clear. The
output is GE2021's phase-up output after both products: positions clear, both bands holding
the products of the address, and the records forgotten. The two product calls enter through
their rows only (`h1`, `h2`), and the parity-phase call through its row at every record band
(`hCq`). -/

namespace FormalRV.Audit.CainXu2026.CxFixup

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.Meaning (restWires)
open FormalRV.Audit.SharedGadgets.SemanticProof (ppUpto)
open FormalRV.QParamSpec.BasisRail (bitWord bitWord_lt testBit_bitWord testBit_bitWord_high bitN
  finset_range_sum_eq_list)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Audit.SharedGadgets.SemanticProof (tripOff)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (ppPreN ppPostN ppWordN testBit_ppWordN mpfCount
  mpfCount_congr neg_one_pow_parity uppQN UNLTable unl_parity parN uppOmega uppQ_pair)
open Matrix

/-- the input: both bands and this gadget's records clear, the entry on the position wires -/
def pfPreN (W pb ps sl ss w kL kH ab pl ph tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  posSetN pb ps sl ss (setRegN (setRegN (setRegN z pl (2 ^ kL) 0) ph (2 ^ kH) 0) cb W 0) W
    (T (tOff + getRegN z ab w))

/-- after both products -/
def pfU2 (W pb ps sl ss w kL kH ab pl ph tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  ppPostN (ab + kL) ph kH (ppPostN ab pl kL (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z))

structure PFGeom (dim W pb ps sl ss w kL kH ab pl ph cb : Nat) : Prop where
  hk : kL + kH = w
  hinj : PosInj pb ps sl ss W
  hlo : ∀ m, m < W → ∀ S, S < 2 ^ kL → posWireN pb ps sl ss m ≠ pl + S
  hhi : ∀ m, m < W → ∀ S, S < 2 ^ kH → posWireN pb ps sl ss m ≠ ph + S
  hadr : ∀ m, m < W → ∀ j, j < w → posWireN pb ps sl ss m ≠ ab + j
  hdim : ∀ m, m < W → posWireN pb ps sl ss m < dim
  hal : ab + w ≤ pl
  hlh : pl + 2 ^ kL ≤ ph
  hhc : ph + 2 ^ kH ≤ cb
  hcb : ∀ m, m < W → posWireN pb ps sl ss m < cb
  hcbd : cb + W ≤ dim

theorem clrP_at (pos : Nat → Nat) (a : Nat → Bool) (N : Nat)
    (hinj : ∀ i, i < N → ∀ j, j < N → pos i = pos j → i = j) :
    ∀ n, n ≤ N → ∀ j, j < n → clrP pos a n (pos j) = false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, hn, j, hj => by
    simp only [clrP]
    by_cases hjn : j = n
    · subst hjn; exact update_eq _ _ _
    · rw [update_neq _ _ _ _ (fun he ↦ hjn (hinj j (by omega) n (by omega) he)),
        clrP_at pos a N hinj n (by omega) j (by omega)]

section Row

variable {dim W pb ps sl ss w kL kH ab pl ph tOff cb : Nat} {T : Nat → Nat}

/-- the products' action on labels -/
def ppLab (dim ab pl ph kL kH : Nat) (a : Nat → Bool) : Nat → Bool :=
  Nat.testBit (ppPostN (ab + kL) ph kH (ppPostN ab pl kL (bitWord a dim)))

theorem getRegN_bw_update {a : Nat → Bool} {x b k : Nat} {v : Bool} (hx : x < dim)
    (hbk : b + k ≤ dim) (hout : x < b ∨ b + k ≤ x) :
    getRegN (bitWord (update a x v) dim) b k = getRegN (bitWord a dim) b k :=
  getRegN_congr (fun j hj ↦ by
    rw [testBit_bitWord _ dim _ (by omega), testBit_bitWord _ dim _ (by omega),
      update_neq _ _ _ _ (by omega)])

theorem ppLab_update (G : PFGeom dim W pb ps sl ss w kL kH ab pl ph cb) (a : Nat → Bool)
    (x : Nat) (v : Bool) (hx : x < dim) (hl : ∀ S, S < 2 ^ kL → x ≠ pl + S)
    (hh : ∀ S, S < 2 ^ kH → x ≠ ph + S) (hA : ∀ j, j < w → x ≠ ab + j) :
    ppLab dim ab pl ph kL kH (update a x v) = update (ppLab dim ab pl ph kL kH a) x v := by
  have hk := G.hk; have hal := G.hal; have hlh := G.hlh; have hhc := G.hhc
  have hcbd := G.hcbd
  have := Nat.two_pow_pos kL; have := Nat.two_pow_pos kH
  have hxl := out_of_ne hl
  have hxh := out_of_ne hh
  have hxa : x < ab ∨ ab + w ≤ x := by
    by_contra hc; exact hA (x - ab) (by omega) (by omega)
  funext q
  simp only [ppLab, ppPostN]
  by_cases hq1 : ph ≤ q ∧ q < ph + 2 ^ kH
  · rw [testBit_setRegN_in hq1.1 hq1.2, update_neq _ _ _ _ (by omega),
      testBit_setRegN_in hq1.1 hq1.2, getRegN_setRegN_off (by omega),
      getRegN_setRegN_off (by omega), getRegN_bw_update hx (by omega) (by omega)]
  · rw [testBit_setRegN_out (by omega)]
    by_cases hq2 : pl ≤ q ∧ q < pl + 2 ^ kL
    · rw [testBit_setRegN_in hq2.1 hq2.2, update_neq _ _ _ _ (by omega),
        testBit_setRegN_out (by omega), testBit_setRegN_in hq2.1 hq2.2,
        getRegN_bw_update hx (by omega) (by omega)]
    · rw [testBit_setRegN_out (by omega)]
      by_cases hqx : q = x
      · subst hqx
        rw [update_eq, testBit_bitWord _ dim _ hx, update_eq]
      · rw [update_neq _ _ _ _ hqx, testBit_setRegN_out (by omega),
          testBit_setRegN_out (by omega)]
        by_cases hqd : q < dim
        · rw [testBit_bitWord _ dim _ hqd, testBit_bitWord _ dim _ hqd, update_neq _ _ _ _ hqx]
        · rw [testBit_bitWord_high _ dim _ (by omega), testBit_bitWord_high _ dim _ (by omega)]

/-- the parity phase on a pair whose records both read `s`: the trips' phases at the set bits -/
theorem uppOmega_wprod {kL kH pl ph tv : Nat} {tb : Nat → Nat} (hcbd : cb + W ≤ dim)
    (a b : Nat → Bool) (s : Nat) (ha : ∀ i, i < W → a (cb + i) = s.testBit i)
    (hb : ∀ i, i < W → b (cb + i) = s.testBit i) :
    uppOmega dim W kL kH pl ph tv cb tb a * star (uppOmega dim W kL kH pl ph tv cb tb b) =
      wprod (fun i a ↦ (-1 : ℂ) ^ mpfCount kL kH pl ph (tripOff W kL tv i) tb (bitWord a dim))
        a b s W := by
  have hr : ∀ x : Nat → Bool, (∀ i, i < W → x (cb + i) = s.testBit i) → ∀ i, i < W →
      (getRegN (bitWord x dim) cb W).testBit i = s.testBit i := by
    intro x hx i hi
    rw [testBit_getRegN, testBit_bitWord _ dim _ (by omega), hx i hi]
    simp [hi]
  have key : ∀ ra rb : Nat, (∀ i, i < W → ra.testBit i = s.testBit i) →
      (∀ i, i < W → rb.testBit i = s.testBit i) → ∀ n, n ≤ W →
      (-1 : ℂ) ^ (∑ i ∈ Finset.range n,
          bitN ra i * mpfCount kL kH pl ph (tripOff W kL tv i) tb (bitWord a dim)) *
        star ((-1 : ℂ) ^ (∑ i ∈ Finset.range n,
          bitN rb i * mpfCount kL kH pl ph (tripOff W kL tv i) tb (bitWord b dim))) =
      wprod (fun i a ↦ (-1 : ℂ) ^ mpfCount kL kH pl ph (tripOff W kL tv i) tb (bitWord a dim))
        a b s n := by
    intro ra rb hra hrb n
    induction n with
    | zero => intro _; simp [wprod]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_add, pow_add, wprod,
        ← ih (by omega)]
      unfold bitN
      rw [hra n (by omega), hrb n (by omega)]
      cases s.testBit n <;> simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul, one_mul,
        pow_zero, mul_one, star_mul']
      ring
  unfold uppOmega parN
  rw [← finset_range_sum_eq_list, ← finset_range_sum_eq_list]
  exact key _ _ (hr a ha) (hr b hb) W le_rfl

/-- **`cxPhaseFixup`'s measuring row, from its calls' rows.** -/
theorem pf_margAction (G : PFGeom dim W pb ps sl ss w kL kH ab pl ph cb) {tb : Nat → Nat}
    (hT : UNLTable W kL kH tOff T tb) (C1 C2 : BaseCom dim)
    (h1 : PairAction C1 (ppPreN pl kL) (fun z ↦ word dim (ppPostN ab pl kL z)))
    (h2 : PairAction C2 (ppPreN ph kH) (fun z ↦ word dim (ppPostN (ab + kL) ph kH z)))
    (Cq : BaseCom dim)
    (hCq : ∀ r, r < 2 ^ W → PairAction Cq (fun z ↦ setRegN z cb W r)
      (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tOff tb r z) • word dim (setRegN z cb W r))) :
    MargAction (Com.useq (reads (posWireN pb ps sl ss) cb dim W)
        (Com.useq C1 (Com.useq C2 (Com.useq Cq (corrsX (posWireN pb ps sl ss) cb dim W)))))
      (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T)
      (restWires dim (gapWires dim cb (cb + W)))
      (fun z ↦ setRegN (uppQN W pb ps sl ss (pfU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z))
        cb (cb + W - cb) 0) := by
  have ⟨hk, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhc, hcb, hcbd⟩ := G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  set pos := posWireN pb ps sl ss with hpos
  have hinj' : ∀ i, i < W → ∀ j, j < W → pos i = pos j → i = j := fun i hi j hj he ↦ by
    by_contra hne; exact hinj i j hi hj hne he
  have hsep : ∀ i, i < W → ∀ j, j < W → pos i ≠ cb + j := fun i hi j _ he ↦ by
    have := hcb i hi; omega
  let Adm : (Nat → Bool) → Prop := fun a ↦
    (∀ S, S < 2 ^ kL → a (pl + S) = false) ∧ (∀ S, S < 2 ^ kH → a (ph + S) = false)
  let ω : Nat → (Nat → Bool) → ℂ := fun i a ↦
    (-1 : ℂ) ^ mpfCount kL kH pl ph (tripOff W kL tOff i) tb (bitWord a dim)
  have hPP : ∀ a b, Adm a → Adm b → c_eval (Com.useq C1 C2) (outerOf dim a b) =
      outerOf dim (ppLab dim ab pl ph kL kH a) (ppLab dim ab pl ph kL kH b) := by
    intro a b ha hb
    have e1 : ∀ c : Nat → Bool, Adm c → ppPreN pl kL (bitWord c dim) = bitWord c dim :=
      fun c hc ↦ setRegN_zero_self (fun S hS ↦ by
        rw [testBit_bitWord _ dim _ (by omega)]; exact hc.1 S hS)
    have e2 : ∀ c : Nat → Bool, Adm c → ppPreN ph kH (ppPostN ab pl kL (bitWord c dim)) =
        ppPostN ab pl kL (bitWord c dim) := fun c hc ↦ setRegN_zero_self (fun S hS ↦ by
      rw [ppPostN, testBit_setRegN_out (by omega), testBit_bitWord _ dim _ (by omega)]
      exact hc.2 S hS)
    have hl : ∀ c : Nat → Bool, ppPostN ab pl kL (bitWord c dim) < 2 ^ dim := fun c ↦
      setRegN_lt (bitWord_lt c dim) (by omega)
    rw [outer_label_word]
    show c_eval C2 (c_eval C1 _) = _
    have h1' := h1 _ _ (bitWord_lt a dim) (bitWord_lt b dim)
    rw [e1 a ha, e1 b hb] at h1'
    have h2' := h2 _ _ (hl a) (hl b)
    rw [e2 a ha, e2 b hb] at h2'
    rw [h1', h2', word_outer]
    rfl
  have hAdm : ∀ a i v, i < W → Adm a → Adm (update a (pos i) v) ∧ Adm (update a (cb + i) v) := by
    intro a i v hi ha
    refine ⟨⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩, ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩⟩
    · rw [update_neq _ _ _ _ (Ne.symm (hlo i hi S hS))]; exact ha.1 S hS
    · rw [update_neq _ _ _ _ (Ne.symm (hhi i hi S hS))]; exact ha.2 S hS
    · rw [update_neq _ _ _ _ (by omega)]; exact ha.1 S hS
    · rw [update_neq _ _ _ _ (by omega)]; exact ha.2 S hS
  have hG : ∀ a i v, i < W → ppLab dim ab pl ph kL kH (update a (pos i) v) =
      update (ppLab dim ab pl ph kL kH a) (pos i) v ∧
      ppLab dim ab pl ph kL kH (update a (cb + i) v) =
      update (ppLab dim ab pl ph kL kH a) (cb + i) v := fun a i v hi ↦
    ⟨ppLab_update G a _ v (hdim i hi) (hlo i hi) (hhi i hi) (hadr i hi),
      ppLab_update G a _ v (by omega) (fun S _ ↦ by omega) (fun S _ ↦ by omega)
        (fun j _ ↦ by omega)⟩
  have hGrec : ∀ a i, i < W → ppLab dim ab pl ph kL kH a (cb + i) = a (cb + i) := by
    intro a i hi
    simp only [ppLab, ppPostN]
    rw [testBit_setRegN_out (by omega), testBit_setRegN_out (by omega),
      testBit_bitWord _ dim _ (by omega)]
  have hω : ∀ i (a : Nat → Bool) (x : Nat) (v : Bool), x < dim →
      (∀ S, S < 2 ^ kL → x ≠ pl + S) → (∀ S, S < 2 ^ kH → x ≠ ph + S) →
      ω i (update a x v) = ω i a := by
    intro i a x v hx hl hh
    show (-1 : ℂ) ^ _ = (-1 : ℂ) ^ _
    have hc := mpfCount_congr (kL := kL) (kH := kH) (pl := pl) (ph := ph)
      (tOff := tripOff W kL tOff i) (tb := tb) (x := bitWord (update a x v) dim)
      (y := bitWord a dim)
      (fun S hS ↦ by
        rw [testBit_bitWord _ dim _ (by omega), testBit_bitWord _ dim _ (by omega),
          update_neq _ _ _ _ (Ne.symm (hl S hS))])
      (fun S hS ↦ by
        rw [testBit_bitWord _ dim _ (by omega), testBit_bitWord _ dim _ (by omega),
          update_neq _ _ _ _ (Ne.symm (hh S hS))])
    rw [hc]
  have hQ : ∀ a b, (∀ k, k < W → a (cb + k) = b (cb + k)) →
      c_eval Cq (outerOf dim a b) = (uppOmega dim W kL kH pl ph tOff cb tb a *
        star (uppOmega dim W kL kH pl ph tOff cb tb b)) • outerOf dim a b :=
    fun a b hab ↦ uppQ_pair hcbd Cq hCq a b hab
  have hΩ : ∀ a b s, (∀ i, i < W → a (cb + i) = s.testBit i) →
      (∀ i, i < W → b (cb + i) = s.testBit i) → uppOmega dim W kL kH pl ph tOff cb tb a *
        star (uppOmega dim W kL kH pl ph tOff cb tb b) = wprod ω a b s W :=
    fun a b s ha hb ↦ uppOmega_wprod hcbd a b s ha hb
  have hωp : ∀ i, i < W → ∀ j, j < W → ∀ a v, ω i (update a (pos j) v) = ω i a :=
    fun i _ j hj a v ↦ hω i a _ v (hdim j hj) (hlo j hj) (hhi j hj)
  have hωr : ∀ i, i < W → ∀ j, j < W → ∀ a v, ω i (update a (cb + j) v) = ω i a :=
    fun i _ j _ a v ↦ hω i a _ v (by omega) (fun S _ ↦ by omega) (fun S _ ↦ by omega)
  have hlt : ∀ z, z < 2 ^ dim →
      pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim ∧
      pfU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim := fun z hz ↦ by
    have h0 : pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim :=
      posSetN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega)) (by omega))
        (fun i hi ↦ hdim i hi)
    exact ⟨h0, setRegN_lt (setRegN_lt h0 (by omega)) (by omega)⟩
  have hnot : ∀ z q, (∀ i, i < W → q ≠ pos i) →
      (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z).testBit q
        = (setRegN (setRegN (setRegN z pl (2 ^ kL) 0) ph (2 ^ kH) 0) cb W 0).testBit q :=
    fun z q hq ↦ testBit_posSetN_off _ _ _ _ _ _ _ q hq
  have hAz : ∀ z, Adm (Nat.testBit (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z)) :=
    fun z ↦ ⟨fun S hS ↦ by
        rw [hnot z _ (fun i hi he ↦ hlo i hi S hS he.symm)]
        simp (disch := omega) only [testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit],
      fun S hS ↦ by
        rw [hnot z _ (fun i hi he ↦ hhi i hi S hS he.symm)]
        simp (disch := omega) only [testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit]⟩
  have hrz : ∀ z i, i < W →
      (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z).testBit (cb + i) = false := by
    intro z i hi
    rw [hnot z _ (fun j hj he ↦ by have := hcb j hj; omega)]
    simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit]
  have hlab : ∀ z, z < 2 ^ dim →
      ppLab dim ab pl ph kL kH (Nat.testBit (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z))
        = Nat.testBit (pfU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z) := fun z hz ↦ by
    simp only [ppLab, bitWord_testBit_lt (hlt z hz).1, pfU2]
  have hgetA : ∀ z b k, ab ≤ b → b + k ≤ ab + w →
      getRegN (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z) b k = getRegN z b k :=
    fun z b k hb hbk ↦ getRegN_congr (fun j hj ↦ by
      rw [hnot z _ (fun i hi he ↦ hadr i hi (b - ab + j) (by omega) (by rw [← he]; omega))]
      simp (disch := omega) only [testBit_setRegN_out])
  have hfv : ∀ z, z < 2 ^ dim → ∀ i, i < W →
      ω i (ppLab dim ab pl ph kL kH
        (Nat.testBit (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z)))
        = if (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z).testBit (pos i) then -1
          else 1 := by
    intro z hz i hi
    have hlo' : ∀ S, S < 2 ^ kL → (pfU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z).testBit
        (pl + S) = ppUpto (getRegN z ab kL) S kL := fun S hS ↦ by
      simp (disch := omega) only [pfU2, ppPostN, testBit_setRegN_out, testBit_setRegN_in,
        Nat.add_sub_cancel_left, testBit_ppWordN, hgetA z ab kL]
    have hhi' : ∀ S, S < 2 ^ kH → (pfU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z).testBit
        (ph + S) = ppUpto (getRegN z (ab + kL) kH) S kH := fun S hS ↦ by
      simp (disch := omega) only [pfU2, ppPostN, testBit_setRegN_in,
        Nat.add_sub_cancel_left, testBit_ppWordN, getRegN_setRegN_off, hgetA z (ab + kL) kH]
    show (-1 : ℂ) ^ mpfCount kL kH pl ph (tripOff W kL tOff i) tb (bitWord _ dim) = _
    rw [hlab z hz, bitWord_testBit_lt (hlt z hz).2, neg_one_pow_parity,
      unl_parity hk hT hi hlo' hhi', pfPreN, testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hi, bitN]
    cases (T (tOff + getRegN z ab w)).testBit i <;> simp
  have hbits : ∀ z, z < 2 ^ dim → ∀ q, q < dim →
      clrP pos (ppLab dim ab pl ph kL kH
        (Nat.testBit (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z))) W q
      = (setRegN (uppQN W pb ps sl ss (pfU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z)) cb
          (cb + W - cb) 0).testBit q := by
    intro z hz q _
    rw [hlab z hz]
    by_cases hq : ∃ j, j < W ∧ q = pos j
    · obtain ⟨j, hj, rfl⟩ := hq
      have := hcb j hj
      rw [clrP_at pos _ W hinj' W le_rfl j hj, testBit_setRegN_out (by omega), uppQN,
        testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hj, Nat.zero_testBit]
    · have hq' : ∀ j, j < W → q ≠ pos j := fun j hj he ↦ hq ⟨j, hj, he⟩
      rw [clrP_off pos _ W q hq', uppQN]
      by_cases hr : cb ≤ q ∧ q < cb + W
      · rw [testBit_setRegN_in hr.1 (by omega), Nat.zero_testBit]
        simp (disch := omega) only [pfU2, ppPostN, testBit_setRegN_out]
        have := hrz z (q - cb) (by omega)
        rwa [show cb + (q - cb) = q by omega] at this
      · rw [testBit_setRegN_out (by omega), testBit_posSetN_off _ _ _ _ _ _ _ q hq']
  intro z z' hz hz'
  have hmix := FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix dim
    ((List.range W).map (fun j ↦ cb + j)) (restWires dim (gapWires dim cb (cb + W)))
    (fun w' hw ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have := List.mem_range.mp hj
      exact (mem_gapRest hcbd _).mpr ⟨by omega, by omega⟩)
    (outerOf dim (clrP pos (ppLab dim ab pl ph kL kH
        (Nat.testBit (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z))) W)
      (clrP pos (ppLab dim ab pl ph kL kH
        (Nat.testBit (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z'))) W))
  rw [List.length_map, List.length_range] at hmix
  rw [word_outer, show c_eval (Com.useq (reads pos cb dim W) (Com.useq C1 (Com.useq C2
      (Com.useq Cq (corrsX pos cb dim W))))) _ = c_eval (Com.useq (reads pos cb dim W) (Com.useq
      (Com.useq C1 C2) (Com.useq Cq (corrsX pos cb dim W)))) _ from rfl,
    pf_pair pos cb W hinj' hsep (fun i hi ↦ hdim i hi) hcbd (Com.useq C1 C2)
      (ppLab dim ab pl ph kL kH) Adm hPP hAdm hG hGrec Cq _ hQ ω hΩ hωp hωr _ _ (hAz z) (hAz z')
      (hrz z) (hrz z') (hfv z hz) (hfv z' hz'), hmix, word_outer]
  congr 1
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [f_to_vec_congr dim _ _ (hbits z hz),
    f_to_vec_congr dim _ _ (hbits z' hz')]

end Row

#verify_clean pf_margAction

end FormalRV.Audit.CainXu2026.CxFixup

/-! ## `cxPhaseFixup`: the parsed call and its row

The lowering is the actual parsed body: the read sweep, the two `powerProduct` calls, one
`maskedPhaseParity` call and the correction sweep. Each call enters through its own transported
row (`Transport`). The row is built over GE2021's define table, whose value lemmas
are reused, and then moved to CainXu's table through the fourteen defines it reads. -/

namespace FormalRV.Audit.CainXu2026.CxFixup

open FormalRV.Audit.GidneyEkera2021
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.CainXu2026.HoareDeferredLowering (readCirc correctionCirc phaseBody
  phase_call_body read_lower)
open FormalRV.Audit.SharedGadgets.SemanticProof (tripOff posOf)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (unlBinds hLoE hHiE ppPreN ppPostN ppWordN uppQN
  UNLTable ppBinds)
open FormalRV.Audit.GidneyEkera2021.FullState (posSet_value ppWord_value halfLo_new halfHi_new
  posWire_valueN tbar_decode pp_rowAction)

/-! ### The spec -/

qparmspec_def sPF from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cxPhaseFixup"

def pfPreE : SExpr :=
  .app "posSet" [.var "W", .app "setReg" [.app "setReg" [.app "setReg" [.var "z", .var "ppLow",
      (SExpr.lit 2).pow hLoE, .lit 0], .var "ppHigh", (SExpr.lit 2).pow hHiE, .lit 0], .var "cb",
      .var "W", .lit 0], .var "posBase", .var "posStride", .var "segLen", .var "segStride",
    .idx "T" ((SExpr.var "tOff").add (.app "getReg" [.var "z", .var "addrBase", .var "w"]))]

def pfQE : SExpr :=
  .app "posSet" [.var "W", .app "setReg" [.app "setReg" [.var "z", .var "ppLow",
      (SExpr.lit 2).pow hLoE,
      .app "ppWord" [hLoE, .app "getReg" [.var "z", .var "addrBase", hLoE]]],
      .var "ppHigh", (SExpr.lit 2).pow hHiE,
      .app "ppWord" [hHiE, .app "getReg" [.var "z", (SExpr.var "addrBase").add hLoE, hHiE]]],
    .var "posBase", .var "posStride", .var "segLen", .var "segStride", .lit 0]

def pfHI : SExpr := (SExpr.var "cb").add (.var "W")

theorem sPF_binders : sPF.binders = [("α", none)] := rfl
theorem sPF_assumes : sPF.assumes = some { ket := fullKet pfPreE } := rfl
theorem sPF_ensures : sPF.ensures = some { ket := gapKet (.var "cb") pfHI pfQE } := rfl

/-- the output word: positions clear, both bands holding the address's products -/
def pfQN (W pb ps sl ss kL kH ab pl ph z : Nat) : Nat :=
  posSetN pb ps sl ss (setRegN (setRegN z pl (2 ^ kL) (ppWordN kL (getRegN z ab kL))) ph (2 ^ kH)
    (ppWordN kH (getRegN z (ab + kL) kH))) W 0

/-! ### Values, at GE2021's table -/

open FormalRV.Audit.CainXu2026.CxFullLeaves (fuel_cast)

section Values

variable (F : Nat) (cc : Ctx) {dim W pb ps sl ss w ab pl ph tv cb z : Nat}
  (h : Binds cc (unlBinds dim W pb ps sl ss w ab pl ph tv cb)) (hz : cc.lookupVar "z" = (z : ℂ))
  (hsl : 0 < sl)

include h hz hsl in
theorem pfPreE_value {T : Nat → Nat} (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ)) :
    SExpr.evalF FormalRV.Audit.GidneyEkera2021.FullState.newDefs (F + 2 * W + 6) cc pfPreE =
      (pfPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.GidneyEkera2021.FullState.newDefs fu cc s x hs
  have hT : SExpr.evalF FormalRV.Audit.GidneyEkera2021.FullState.newDefs (F + 2 * W + 5) cc
      (.idx "T" ((SExpr.var "tOff").add (.app "getReg" [.var "z", .var "addrBase", .var "w"]))) =
      ((T (tv + getRegN z ab w) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "tOff" tv) _)
      (getReg_value _ FullState.new_getReg_lookup (F + 2 * W + 4) cc _ _ _ z ab w
        (v _ _ hz _) (v _ _ (h.get "addrBase" ab) _) (v _ _ (h.get "w" w) _)))]
    exact harrT _
  refine fuel_cast (posSet_value (F + 1) cc _ _ _ _ _ _ _ W _ pb ps sl ss _ hsl
    (v _ _ (h.get "W" W) _)
    (fuel_cast (setReg_value _ FullState.new_setReg_lookup (F + 2 * W + 4) cc _ _ _ _
    _ cb W 0 (setReg_value _ FullState.new_setReg_lookup (F + 2 * W + 3) cc _ _ _ _ _ ph
        (2 ^ (w - w / 2)) 0
        (setReg_value _ FullState.new_setReg_lookup (F + 2 * W + 2) cc _ _ _ _ z pl
          (2 ^ (w / 2)) 0 (v _ _ hz _) (v _ _ (h.get "ppLow" pl) _)
          (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
            (halfLo_new (F + 2 * W + 1) cc (h.get "w" w)))
          (evalF_lit_any _ _ _ _))
        (v _ _ (h.get "ppHigh" ph) _)
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
          (halfHi_new (F + 2 * W + 2) cc (h.get "w" w)))
        (evalF_lit_any _ _ _ _))
      (v _ _ (h.get "cb" cb) _) (v _ _ (h.get "W" W) _) (evalF_lit_any _ _ _ _)) (by omega))
    (v _ _ (h.get "posBase" pb) _) (v _ _ (h.get "posStride" ps) _)
    (v _ _ (h.get "segLen" sl) _) (v _ _ (h.get "segStride" ss) _) (fuel_cast hT (by omega)))
    (by omega)

include h hz hsl in
theorem pfQE_value :
    SExpr.evalF FormalRV.Audit.GidneyEkera2021.FullState.newDefs (F + 2 * W + 6) cc pfQE =
      (pfQN W pb ps sl ss (w / 2) (w - w / 2) ab pl ph z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.GidneyEkera2021.FullState.newDefs fu cc s x hs
  have hLo := fun fu ↦ halfLo_new fu cc (h.get "w" w)
  have hHi := fun fu ↦ halfHi_new fu cc (h.get "w" w)
  refine fuel_cast (posSet_value (F + 1) cc _ _ _ _ _ _ _ W _ pb ps sl ss 0 hsl
    (v _ _ (h.get "W" W) _)
    (fuel_cast (setReg_value _ FullState.new_setReg_lookup (F + 2 * W + 4) cc _ _ _ _ _ ph
      (2 ^ (w - w / 2)) _
      (setReg_value _ FullState.new_setReg_lookup (F + 2 * W + 3) cc _ _ _ _ z pl
        (2 ^ (w / 2)) _ (v _ _ hz _) (v _ _ (h.get "ppLow" pl) _)
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (hLo (F + 2 * W + 2)))
        (ppWord_value (F + 2 * W) cc _ _ _ _ (hLo (F + 2 * W + 1))
          (getReg_value _ FullState.new_getReg_lookup (F + 2 * W + 1) cc _ _ _ z ab _
            (v _ _ hz _) (v _ _ (h.get "addrBase" ab) _) (hLo (F + 2 * W)))))
      (v _ _ (h.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (hHi (F + 2 * W + 3)))
      (ppWord_value (F + 2 * W + 1) cc _ _ _ _ (hHi (F + 2 * W + 2))
        (getReg_value _ FullState.new_getReg_lookup (F + 2 * W + 2) cc _ _ _ z _ _
          (v _ _ hz _) (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "addrBase" ab) _)
            (hLo (F + 2 * W + 1))) (hHi (F + 2 * W + 1))))) (by omega))
    (v _ _ (h.get "posBase" pb) _) (v _ _ (h.get "posStride" ps) _)
    (v _ _ (h.get "segLen" sl) _) (v _ _ (h.get "segStride" ss) _) (evalF_lit_any _ _ _ _))
    (by omega)

end Values

end FormalRV.Audit.CainXu2026.CxFixup

/-! ## `cxPhaseFixup`: requires, lowering, and the row -/

namespace FormalRV.Audit.CainXu2026.CxFixup

open FormalRV.Audit.GidneyEkera2021
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.CainXu2026.HoareDeferredLowering (readCirc correctionCirc phaseBody
  phase_call_body read_lower)
open FormalRV.Audit.SharedGadgets.SemanticProof (tripOff posOf)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (unlBinds hLoE hHiE readsAt_var ppPreN ppPostN ppWordN
  uppQN UNLTable testBit_ppWordN)
open FormalRV.Audit.GidneyEkera2021.FullState (posWire_valueN halfLo_new halfHi_new tbar_decode)

/-! ### The requires, decoded -/

theorem pf_geom (F : Nat) (c : Ctx) {dim W pb ps sl ss w ab pl ph tv cb : Nat}
    {T tb : Nat → Nat} (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds FormalRV.Audit.GidneyEkera2021.FullState.newDefs (F + 4) c sPF.requires) :
    PFGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb
      ∧ UNLTable W (w / 2) (w - w / 2) tv T tb ∧ 0 < sl ∧ 1 < w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.GidneyEkera2021.FullState.newDefs fu c' s x hs
  have hsl := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "segLen" sl) _) h3
  have hw1 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "w" w) _) h2
  have hW : toN (SExpr.evalF FullState.newDefs (F + 4) c (.var "W")) = W :=
    valN_toN (v _ _ _ (hc.get "W" W) _)
  have pw : ∀ (c' : Ctx) (m : String) (i : Nat),
      Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      c'.lookupVar m = (i : ℂ) →
      SExpr.evalF FullState.newDefs (F + 4) c' (.app "posWire" [.var "posBase",
        .var "posStride", .var "segLen", .var "segStride", .var m]) =
        (posWireN pb ps sl ss i : ℂ) := by
    intro c' m i hc' hm
    exact posWire_valueN (F + 3) c' _ _ _ _ _ pb ps sl ss i hsl
      (v _ _ _ (hc'.get "posBase" pb) _) (v _ _ _ (hc'.get "posStride" ps) _)
      (v _ _ _ (hc'.get "segLen" sl) _) (v _ _ _ (hc'.get "segStride" ss) _) (v _ _ _ hm _)
  have hb : ∀ (c' : Ctx) (s : String), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      s ∉ ["dim", "W", "posBase", "posStride", "segLen", "segStride", "w", "addrBase", "ppLow",
        "ppHigh", "tOff", "cb"] → ∀ x : ℂ, Binds (c'.withVar s x)
          (unlBinds dim W pb ps sl ss w ab pl ph tv cb) := by
    intro c' s hc' hs x
    exact hc'.bind s (fun p hp he ↦ hs (by rw [← he]; exact List.mem_map_of_mem hp)) x
  have pL : ∀ (c' : Ctx), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      SExpr.evalF FormalRV.Audit.GidneyEkera2021.FullState.newDefs (F + 4) c'
        ((SExpr.lit 2).pow (.app "halfLo" [.var "w"])) = ((2 ^ (w / 2) : Nat) : ℂ) :=
    fun c' hc' ↦ valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (halfLo_new (F + 3) c' (hc'.get "w" w))
  have pH : ∀ (c' : Ctx), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      SExpr.evalF FormalRV.Audit.GidneyEkera2021.FullState.newDefs (F + 4) c'
        ((SExpr.lit 2).pow (.app "halfHi" [.var "w"])) = ((2 ^ (w - w / 2) : Nat) : ℂ) :=
    fun c' hc' ↦ valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (halfHi_new (F + 3) c' (hc'.get "w" w))
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ppLow" pl) _) h10,
    le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppLow" pl) _) (pL c hc))
      (v _ _ _ (hc.get "ppHigh" ph) _) h11,
    le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _) (pH c hc))
      (v _ _ _ (hc.get "cb" cb) _) h13, ?_,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "cb" cb) _)
      (v _ _ _ (hc.get "W" W) _)) (v _ _ _ (hc.get "dim" dim) _) h15⟩,
    tbar_decode F c (hc.get "W" W) (readsAt_var (hc.get "w" w) (by decide) (by decide))
      (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr h16, hsl, hw1⟩
  · intro i j hi hj hij
    have hcm := hb _ "u" hc (by decide) (i : ℂ)
    have hcn := hb _ "v" hcm (by decide) (j : ℂ)
    have hm : ((c.withVar "u" (i : ℂ)).withVar "v" (j : ℂ)).lookupVar "u" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have hn : ((c.withVar "u" (i : ℂ)).withVar "v" (j : ℂ)).lookupVar "v" = (j : ℂ) :=
      lookupVar_withVar_shadows _ _ _
    have h := h5 i (by rw [hW]; exact hi) j
      (by rw [valN_toN (v _ _ _ (hcm.get "W" W) _)]; exact hj)
      (holds_ne _ _ _ _ _ _ _ (v _ _ _ hm _) (v _ _ _ hn _) hij)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "u" i hcn hm) (pw _ "v" j hcn hn) h
  · intro m hm S hS
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h6 m (by rw [hW]; exact hm) S (by rw [valN_toN (pL _ hcm)]; exact hS)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "u" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppLow" pl) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm S hS
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h7 m (by rw [hW]; exact hm) S (by rw [valN_toN (pH _ hcm)]; exact hS)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "u" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppHigh" ph) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm j hj
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    have hcj := hb _ "j" hcm (by decide) (j : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h8 m (by rw [hW]; exact hm) j
      (by rw [valN_toN (v _ _ _ (hcm.get "w" w) _)]; exact hj)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "u" m hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "addrBase" ab) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    exact lt_of_holds _ _ _ _ _ _ _ (pw _ "u" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "dim" dim) _) (h9 m (by rw [hW]; exact hm))
  · intro m hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    exact lt_of_holds _ _ _ _ _ _ _ (pw _ "u" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "cb" cb) _) (h14 m (by rw [hW]; exact hm))

/-! ### The output word -/

theorem pfQ_eq {dim W pb ps sl ss w kL kH ab pl ph tOff cb : Nat} {T : Nat → Nat}
    (G : PFGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) :
    setRegN (uppQN W pb ps sl ss (pfU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z)) cb
        (cb + W - cb) 0
      = setRegN (pfQN W pb ps sl ss kL kH ab pl ph z) cb (cb + W - cb) 0 := by
  have ⟨hk, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhc, hcb, hcbd⟩ := G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  have hgetA : ∀ b k, ab ≤ b → b + k ≤ ab + w →
      getRegN (pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z) b k = getRegN z b k :=
    fun b k hb hbk ↦ getRegN_congr (fun j hj ↦ by
      rw [pfPreN, testBit_posSetN_off _ _ _ _ _ _ _ _
        (fun i hi he ↦ hadr i hi (b - ab + j) (by omega) (by rw [← he]; omega))]
      simp (disch := omega) only [testBit_setRegN_out])
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hr : cb ≤ q ∧ q < cb + W
  · rw [testBit_setRegN_in hr.1 (by omega), testBit_setRegN_in hr.1 (by omega)]
  · rw [testBit_setRegN_out (by omega), testBit_setRegN_out (by omega), uppQN, pfQN]
    by_cases hq : ∃ j, j < W ∧ q = posWireN pb ps sl ss j
    · obtain ⟨j, hj, rfl⟩ := hq
      rw [testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hj, testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hj]
    · push Not at hq
      rw [testBit_posSetN_off _ _ _ _ _ _ _ q hq, testBit_posSetN_off _ _ _ _ _ _ _ q hq]
      simp only [pfU2, ppPostN]
      rw [getRegN_setRegN_off (z := pfPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z)
          (b := pl) (n := 2 ^ kL) (b' := ab + kL) (n' := kH) (by omega),
        hgetA ab kL (by omega) (by omega), hgetA (ab + kL) kH (by omega) (by omega)]
      by_cases h1 : ph ≤ q ∧ q < ph + 2 ^ kH
      · simp (disch := omega) only [testBit_setRegN_in]
      · by_cases h2 : pl ≤ q ∧ q < pl + 2 ^ kL
        · simp (disch := omega) only [testBit_setRegN_out, testBit_setRegN_in]
        · simp (disch := omega) only [testBit_setRegN_out, pfPreN,
            testBit_posSetN_off _ _ _ _ _ _ _ q hq]

/-! ### The lowering -/

theorem corr_lower (dim fuel pb ps sl ss cb i : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt cxGadgets aenv (fuel + 2) (("i", 0 + i) :: env)
      (correctionCirc pb ps sl ss cb)).toBaseCom aenv dim venv 0 =
      some (crX (posOf pb ps sl ss i) (cb + i)) := by
  have he : elabAt cxGadgets aenv (fuel + 2) (("i", 0 + i) :: env)
      (correctionCirc pb ps sl ss cb) =
      .cif (.lit (cb + i)) (.X (.lit (posOf pb ps sl ss i))) := by
    simp only [correctionCirc, elab_cif, elab_X, SharedGadgets.ResourceProof.phPos,
      Nat.zero_add, posOf]
    rfl
  rw [he]
  exact toBaseCom_cif aenv dim venv _ _ _ (toBaseCom_X aenv dim venv _)

theorem pf_lower (dim fuel W pb ps sl ss w ab pl ph tv cb : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) (C1 C2 Cq : BaseCom dim)
    (h1 : (elabAt cxGadgets aenv (fuel + 13) env
      (.call "powerProduct" [.lit (w / 2), .lit ab, .lit pl] .idM)).toBaseCom aenv dim venv 0
        = some C1)
    (h2 : (elabAt cxGadgets aenv (fuel + 12) env
      (.call "powerProduct" [.lit (w - w / 2), .lit (ab + w / 2), .lit ph] .idM)).toBaseCom
        aenv dim venv 0 = some C2)
    (hq : (elabAt cxGadgets aenv (fuel + 11) env
      (.call "maskedPhaseParity" [.lit W, .lit (w / 2), .lit (w - w / 2), .lit pl, .lit ph,
        .lit tv, .lit cb] .idM)).toBaseCom aenv dim venv 0 = some Cq) :
    (elabAt cxGadgets aenv (fuel + 16) env
      (.call "cxPhaseFixup" [.lit W, .lit pb, .lit ps, .lit sl, .lit ss,
        .lit w, .lit ab, .lit pl, .lit ph, .lit tv, .lit cb] .idM)).toBaseCom aenv dim venv 0 =
      some (Com.useq (reads (posOf pb ps sl ss) cb dim W)
        (Com.useq C1 (Com.useq C2 (Com.useq Cq (corrsX (posOf pb ps sl ss) cb dim W))))) := by
  rw [phase_call_body, phaseBody, elab_seq, elab_seq, elab_seq, elab_seq]
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_
    (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h1
      (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h2
        (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ hq ?_)))
  · rw [elab_forRange]
    change (unrollAsc _ W).toBaseCom aenv dim venv 0 = _
    exact toBaseCom_unrollAsc aenv dim venv 0 _ _
      (fun i => read_lower dim (fuel + 11) pb ps sl ss cb i aenv env venv) W
  · rw [elab_forRange]
    change (unrollAsc _ W).toBaseCom aenv dim venv 0 = _
    exact toBaseCom_unrollAsc aenv dim venv 0 _ _
      (fun i => corr_lower dim (fuel + 8) pb ps sl ss cb i aenv env venv) W

#verify_clean pf_geom
#verify_clean pfQ_eq
#verify_clean pf_lower

end FormalRV.Audit.CainXu2026.CxFixup

/-! ## `cxPhaseFixup`: the parsed call and its row -/

namespace FormalRV.Audit.CainXu2026.CxFixup

open FormalRV.Audit.CainXu2026 FormalRV.Audit.GidneyEkera2021
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam FormalRV.QParam.GateLang
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.SharedGadgets.SemanticProof (tripOff posOf)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (unlBinds ppBinds mppCtx_binds UNLTable uppQN)
open FormalRV.Audit.GidneyEkera2021.FullState (mpp_rowAction pp_rowAction)
open FormalRV.QParamSpec.GenvCongr (block_defEnv_congr)

/-! ### The define table the row reads -/

def pfDefs : List String :=
  ["posSet", "posXor", "posGet", "posWire", "xorBitAt", "bit", "setReg", "getReg", "halfLo",
    "halfHi", "ppWord", "ppSpec", "gePhaseWord", "gePhaseCoeff"]

theorem pf_agree : DefAgreeOn FormalRV.Audit.GidneyEkera2021.FullState.newDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs pfDefs := by
  intro nm hnm
  simp only [pfDefs, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl <;> rfl

theorem pf_closed : DefClosedOn FormalRV.Audit.GidneyEkera2021.FullState.newDefs pfDefs := by
  intro nm hnm d hd
  simp only [pfDefs, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl <;> (conv at hd => lhs; whnf) <;> cases hd <;> simp [SExpr.appsOf, pfDefs]

/-- **`cxPhaseFixup`, the parsed call and its row**, from its calls' rows only. -/
theorem pf_parsedCall (F G dim W pb ps sl ss w ab pl ph tv cb : Nat) (T tb : Nat → Nat)
    (c : Ctx) (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb)) (aenv : ArrEnv)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 16) eenv
        (Circ.call "cxPhaseFixup"
          [GExpr.lit W, GExpr.lit pb, GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit w,
            GExpr.lit ab, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv, GExpr.lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sPF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * W + 6) c dim C := by
  have b1 : Binds (bindCtx c (ppBinds dim (w / 2) ab pl)) (ppBinds dim (w / 2) ab pl) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have b2 : Binds (bindCtx c (ppBinds dim (w - w / 2) (ab + w / 2) ph))
      (ppBinds dim (w - w / 2) (ab + w / 2) ph) := by simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C1, l1, r1⟩ := Transport.pp_parsedCall F (G + 6) dim (w / 2) ab pl _ b1 aenv eenv venv
  obtain ⟨C2, l2, r2⟩ := Transport.pp_parsedCall F (G + 5) dim (w - w / 2) (ab + w / 2) ph _ b2
    aenv eenv venv
  obtain ⟨Cq, lq, rq⟩ := Transport.mpp_parsedCall F (G + 4) dim W (w / 2) (w - w / 2) pl ph tv cb
    tb _ (mppCtx_binds c dim W _ _ pl ph tv cb) aenv htb harr eenv venv
  refine ⟨_, pf_lower dim G W pb ps sl ss w ab pl ph tv cb aenv eenv venv C1 C2 Cq l1 l2 lq, ?_⟩
  have hx := fun g z ↦ hc.word (by simp) g z
  have hB : Block sPF FormalRV.Audit.GidneyEkera2021.FullState.newDefs (F + 2 * W + 6) c dim
      (Com.useq (reads (posOf pb ps sl ss) cb dim W)
        (Com.useq C1 (Com.useq C2 (Com.useq Cq (corrsX (posOf pb ps sl ss) cb dim W))))) := by
    by_cases hG : PFGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb
        ∧ UNLTable W (w / 2) (w - w / 2) tv T tb ∧ 0 < sl ∧ 1 < w
    · obtain ⟨G0, hT, hsl, hw1⟩ := hG
      have ⟨hk, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhc, hcb, hcbd⟩ := G0
      have := Nat.two_pow_pos (w / 2)
      have := Nat.two_pow_pos (w - w / 2)
      have hact := pf_margAction G0 hT C1 C2
        (pp_rowAction F dim (w / 2) ab pl _ b1 ⟨by omega, by omega, by omega⟩ C1
          (Transport.shared_back (b1 := FullState.newPP) (b2 := Transport.sPP)
            ⟨rfl, rfl, rfl, rfl⟩ (by apps_ok Transport.sPP) (by apps_ok Transport.sPP) r1))
        (pp_rowAction F dim (w - w / 2) (ab + w / 2) ph _ b2 ⟨by omega, by omega, by omega⟩ C2
          (Transport.shared_back (b1 := FullState.newPP) (b2 := Transport.sPP)
            ⟨rfl, rfl, rfl, rfl⟩ (by apps_ok Transport.sPP) (by apps_ok Transport.sPP) r2))
        Cq (mpp_rowAction F dim W (w / 2) (w - w / 2) pl ph tv cb tb _
          (mppCtx_binds c dim W _ _ pl ph tv cb) harr hlh hhc hcbd Cq
          (Transport.shared_back (b1 := FullState.newMPP) (b2 := Transport.sMPP)
            ⟨rfl, rfl, rfl, rfl⟩ (by apps_ok Transport.sMPP) (by apps_ok Transport.sMPP) rq))
      rw [show (fun z ↦ setRegN (uppQN W pb ps sl ss
          (pfU2 W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T z)) cb (cb + W - cb) 0)
          = (fun z ↦ setRegN (pfQN W pb ps sl ss (w / 2) (w - w / 2) ab pl ph z) cb
            (cb + W - cb) 0) from funext (pfQ_eq G0)] at hact
      exact block_of_margAction sPF FullState.newDefs (F + 2 * W + 6) dim c _ pfPreE
        (.var "cb") pfHI pfQE (pfPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T)
        (pfQN W pb ps sl ss (w / 2) (w - w / 2) ab pl ph) cb (cb + W) sPF_binders sPF_assumes
        sPF_ensures (hc.get "dim" dim) (by omega) hcbd
        (fun g _ z ↦ pfPreE_value F _ (hx g z) (wordVar c g z) hsl harrT)
        (fun g _ z ↦ pfQE_value F _ (hx g z) (wordVar c g z) hsl)
        (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
        (fun g _ z ↦ evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
          (valN_var _ _ _ _ _ ((hx g z).get "W" W)))
        (fun _ _ ↦ hact)
    · exact block_of_not_req sPF FullState.newDefs (F + 2 * W + 6) dim c _ sPF_binders
        (fun g hr ↦ hG (pf_geom (F + 2 * W + 2) _ (hc.amp g) harrT harr hr))
  exact (block_defEnv_congr FormalRV.Audit.GidneyEkera2021.FullState.newDefs
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs pfDefs pf_agree
    pf_closed (F + 2 * W + 6) sPF
    (by delta sPF; simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
      Writer.appsOf, Band.appsOf, SExpr.appsOf, pfDefs])
    (by delta sPF; simp [SProp'.appsOf, SExpr.appsOf, pfDefs]) dim _ c).mp hB

#verify_clean pf_agree
#verify_clean pf_closed
#verify_clean pf_parsedCall

end FormalRV.Audit.CainXu2026.CxFixup
