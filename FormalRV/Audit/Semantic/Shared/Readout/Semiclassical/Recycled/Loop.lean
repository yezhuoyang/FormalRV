import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Step

/-!
# The window loop of a recycled-window phase estimation

Window `k` reads `qpeW wE nE k = min(wE, nE − k·wE)` exponent bits from position `k·wE`: its
Hadamards, its multiplication `Mf k`, its readout.  `qpeRun … m` is the state after `m` windows
and `qpeLoop … m` the command of the first `m` (`c_eval_qpeLoop`).  The multiplication of window
`k` writes its records on `[c0 + k·X, c0 + (k+1)·X)`; `qpeRecs m` are those of the first `m`.

`qpe_loop`: from the branch family before any window, its earlier records `B0` (below the
windows' records) forgotten, the first `m` windows leave, their multiplications' records
forgotten too, the branch family after `qpePos m = min(m·wE, nE)` read bits, the registers
`regsAt m` — for any multiplications whose word maps move the registers from `regsAt k` to
`regsAt (k + 1)` (`hreg`) and leave the earlier records alone.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParam.Ex1 (hBandCom)
open FormalRV.Audit.Shared.Runway (ixSet)
open FormalRV.Audit.Shared.FullState (hadS)
open FormalRV.Audit.Shared.WordContract (Vec word setRegN PairAction MargAction Cells clrN
  mem_gapRest gapRest_lt gapWires)
open Matrix
open scoped ComplexOrder

/-- Window `k`'s width: the exponent's remaining bits, at most `wE`. -/
def qpeW (wE nE k : Nat) : Nat := if wE < nE - k * wE then wE else nE - k * wE

theorem qpeW_le (wE nE k : Nat) : qpeW wE nE k ≤ wE := by
  unfold qpeW; split_ifs <;> omega

/-- The read position after `m` windows. -/
def qpePos (wE nE m : Nat) : Nat := min (m * wE) nE

theorem qpePos_window {wE nE m : Nat} (hm : m * wE < nE) :
    qpePos wE nE m = m * wE ∧ qpePos wE nE m + qpeW wE nE m = qpePos wE nE (m + 1) := by
  unfold qpePos qpeW
  have hmw : (m + 1) * wE = m * wE + wE := by ring
  refine ⟨by omega, ?_⟩
  split_ifs <;> rw [hmw] <;> omega

/-- The multiplications' records of the first `m` windows, window `k`'s at `[c0 + k·X, c0 +
(k+1)·X)`. -/
noncomputable def qpeRecs (dim c0 X : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => restWires dim (gapWires dim (c0 + m * X) (c0 + m * X + X)) ++ qpeRecs dim c0 X m

theorem qpeRecs_mem (dim c0 X : Nat) : ∀ m, c0 + m * X ≤ dim → ∀ q ∈ qpeRecs dim c0 X m,
    c0 ≤ q ∧ q < c0 + m * X
  | 0, _, q, hq => by simp [qpeRecs] at hq
  | m + 1, h, q, hq => by
      have hmX : (m + 1) * X = m * X + X := by ring
      rcases List.mem_append.mp hq with hq | hq
      · have := (mem_gapRest (by rw [hmX] at h; omega) q).mp hq
        rw [hmX]; omega
      · have := qpeRecs_mem dim c0 X m (by rw [hmX] at h; omega) q hq
        rw [hmX]; omega

/-- The state after `m` windows. -/
noncomputable def qpeRun (dim xw R0 nA wE nE : Nat) (Mf : Nat → BaseCom dim)
    (ρ0 : DensityMat dim) : Nat → DensityMat dim
  | 0 => ρ0
  | m + 1 => c_eval (qpeRead dim xw R0 nA (m * wE) (qpeW wE nE m))
      (c_eval (Mf m) (c_eval (hBandCom dim xw (qpeW wE nE m))
        (qpeRun dim xw R0 nA wE nE Mf ρ0 m)))

/-- The first `m` windows, as one command. -/
noncomputable def qpeLoop (dim xw R0 nA wE nE : Nat) (Mf : Nat → BaseCom dim) (m : Nat) :
    BaseCom dim :=
  (List.range m).foldl (fun acc k ↦ Com.useq acc
    (Com.useq (hBandCom dim xw (qpeW wE nE k))
      (Com.useq (Mf k) (qpeRead dim xw R0 nA (k * wE) (qpeW wE nE k))))) Com.cskip

theorem qpeLoop_succ (dim xw R0 nA wE nE : Nat) (Mf : Nat → BaseCom dim) (m : Nat) :
    qpeLoop dim xw R0 nA wE nE Mf (m + 1) = Com.useq (qpeLoop dim xw R0 nA wE nE Mf m)
      (Com.useq (hBandCom dim xw (qpeW wE nE m))
        (Com.useq (Mf m) (qpeRead dim xw R0 nA (m * wE) (qpeW wE nE m)))) := by
  simp only [qpeLoop, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The command of the first `m` windows runs them. -/
theorem c_eval_qpeLoop (dim xw R0 nA wE nE : Nat) (Mf : Nat → BaseCom dim)
    (ρ0 : DensityMat dim) : ∀ m,
    c_eval (qpeLoop dim xw R0 nA wE nE Mf m) ρ0 = qpeRun dim xw R0 nA wE nE Mf ρ0 m
  | 0 => by simp [qpeLoop, qpeRun]
  | m + 1 => by
      rw [qpeLoop_succ, c_eval_useq, c_eval_useq, c_eval_useq,
        c_eval_qpeLoop dim xw R0 nA wE nE Mf ρ0 m]
      rfl

/-- The states of the run are positive. -/
theorem qpeRun_psd (dim xw R0 nA wE nE : Nat) (Mf : Nat → BaseCom dim) (ρ0 : DensityMat dim)
    (hρ0 : ρ0.PosSemidef) : ∀ m, (qpeRun dim xw R0 nA wE nE Mf ρ0 m).PosSemidef
  | 0 => hρ0
  | m + 1 => FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _
    (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _
    (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _
      (qpeRun_psd dim xw R0 nA wE nE Mf ρ0 hρ0 m)))

section Loop

variable {K p1 p2 PL xw wE R0 nE : Nat}

/-- **The window loop on the branch family.**  From the branch family before any window,
the records `B0` on `[b0, c0)` forgotten, the first `m` windows leave, their multiplications'
records forgotten too, the branch family after `qpePos m` read bits with the registers
`regsAt m`. -/
theorem qpe_loop {dim : Nat} (L : QPELayout p1 p2 PL xw wE R0 nE) (hK : K < 2 ^ dim)
    (h1 : p1 + PL ≤ dim) (h2' : p2 + PL ≤ dim) (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    {Pcm nA nM b0 c0 X : Nat} (hnA : 0 < nA) (h2 : nE ≤ 2 * nA)
    (hcov : ∀ k < nM, k * wE < nE) (hrec : c0 + nM * X ≤ dim)
    (hrecW : c0 + nM * X ≤ xw ∨ xw + wE ≤ b0) (hrecR : c0 + nM * X ≤ R0 ∨ R0 + nE ≤ b0)
    (hbc : b0 ≤ c0) (B0 : List Nat) (hB0 : ∀ q ∈ B0, b0 ≤ q ∧ q < c0)
    (regsAt : Nat → (Nat × Nat) × Nat → Nat × Nat)
    (Mf : Nat → BaseCom dim) (inM gM : Nat → Nat → Nat) (Lc : Nat → List (Nat × Bool))
    (hH : ∀ k < nM, PairAction (hBandCom dim xw (qpeW wE nE k))
      (fun z ↦ setRegN z xw (qpeW wE nE k) 0)
      (fun z ↦ hadS (qpeW wE nE k) • ∑ a ∈ Finset.range (2 ^ qpeW wE nE k),
        word dim (setRegN z xw (qpeW wE nE k) a)))
    (hM : ∀ k < nM, MargAction (Mf k) (inM k)
      (restWires dim (gapWires dim (c0 + k * X) (c0 + k * X + X))) (gM k))
    (hcells : ∀ k < nM, ∀ (regs : Nat × Nat) (a r : Nat),
      Cells (Lc k) (qpeWord K p1 p2 PL xw wE R0 nE regs a r))
    (hLB : ∀ k < nM, ∀ c ∈ Lc k, c.1 < b0 ∨ c0 + k * X ≤ c.1)
    (hinp : ∀ k < nM, ∀ x, x < 2 ^ dim → Cells (Lc k) x → inM k x = x)
    (hgB : ∀ k < nM, ∀ x, x < 2 ^ dim → Cells (Lc k) x → ∀ q, b0 ≤ q → q < c0 + k * X →
      (gM k x).testBit q = x.testBit q)
    (hgclr : ∀ k < nM, ∀ (B : List Nat), (∀ q ∈ B, b0 ≤ q ∧ q < c0 + k * X) →
      ∀ x, x < 2 ^ dim → Cells (Lc k) x → gM k (clrN B x) = clrN B (gM k x))
    (hgR : ∀ k < nM, ∀ x, x < 2 ^ dim → Cells (Lc k) x → ∀ q, c0 + k * X ≤ q →
      q < c0 + k * X + X → (gM k x).testBit q = false)
    (hreg : ∀ k < nM, ∀ x ∈ ixSet Pcm (qpePos wE nE k), ∀ a < 2 ^ qpeW wE nE k, ∀ r,
      gM k (qpeWord K p1 p2 PL xw wE R0 nE (regsAt k x) a r) =
        qpeWord K p1 p2 PL xw wE R0 nE (regsAt (k + 1) (x.1, x.2 + 2 ^ qpePos wE nE k * a)) a r)
    (ρ0 : DensityMat dim) (hρ0 : ρ0.PosSemidef)
    (h0 : forgetRest dim B0 ρ0 = qpePhi dim K p1 p2 PL xw wE R0 nE (regsAt 0) Pcm nA 0 0 *
      (qpePhi dim K p1 p2 PL xw wE R0 nE (regsAt 0) Pcm nA 0 0)ᴴ) :
    ∀ m ≤ nM, forgetRest dim (qpeRecs dim c0 X m ++ B0) (qpeRun dim xw R0 nA wE nE Mf ρ0 m) =
      ∑ r ∈ Finset.range (2 ^ qpePos wE nE m),
        qpePhi dim K p1 p2 PL xw wE R0 nE (regsAt m) Pcm nA (qpePos wE nE m) r *
          (qpePhi dim K p1 p2 PL xw wE R0 nE (regsAt m) Pcm nA (qpePos wE nE m) r)ᴴ := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [qpeRecs, qpeRun, qpePos, Nat.zero_mul, Nat.zero_le, min_eq_left, pow_zero,
        Finset.sum_range_one, List.nil_append]
      exact h0
  | succ m ih =>
      intro hm
      have IH := ih (by omega)
      obtain ⟨hp, hpw'⟩ := qpePos_window (hcov m (by omega))
      have hmX : c0 + m * X + X ≤ c0 + nM * X := by
        have : (m + 1) * X ≤ nM * X := Nat.mul_le_mul_right X hm
        rw [show (m + 1) * X = m * X + X by ring] at this
        omega
      have hρ := qpeRun_psd dim xw R0 nA wE nE Mf ρ0 hρ0 m
      have hBm0 := qpeRecs_mem dim c0 X m (by omega)
      have hBm : ∀ q ∈ qpeRecs dim c0 X m ++ B0, b0 ≤ q ∧ q < c0 + m * X := fun q hq ↦ by
        rcases List.mem_append.mp hq with hq | hq
        · have := hBm0 q hq; omega
        · have := hB0 q hq; omega
      have hRm : ∀ q ∈ restWires dim (gapWires dim (c0 + m * X) (c0 + m * X + X)),
          c0 + m * X ≤ q ∧ q < c0 + m * X + X := fun q hq ↦ (mem_gapRest (by omega) q).mp hq
      have hS := qpe_window_step L hK h1 h2' hx hfit (Mf m) (inM m) (gM m)
        (restWires dim (gapWires dim (c0 + m * X) (c0 + m * X + X))) (Lc m) (regsAt m)
        (regsAt (m + 1)) Pcm nA (qpePos wE nE m) (qpeW wE nE m) hnA (qpeW_le wE nE m)
        (by have := hcov m (by omega); unfold qpePos qpeW at *; split_ifs <;> omega)
        (by have := hcov m (by omega); unfold qpePos qpeW at *; split_ifs <;> omega)
        (hH m (by omega)) (hM m (by omega)) (gapRest_lt (by omega)) (qpeRecs dim c0 X m ++ B0)
        (fun q hq ↦ by have := hBm q hq; omega)
        (fun q hq ↦ by
          rcases List.mem_append.mp hq with hq | hq
          · have := hRm q hq; omega
          · have := hBm q hq; omega)
        (hcells m (by omega))
        (fun c hc q hq ↦ by have := hLB m (by omega) c hc; have := hBm q hq; omega)
        (hinp m (by omega))
        (fun x hx hc q hq ↦ hgB m (by omega) x hx hc q (hBm q hq).1 (hBm q hq).2)
        (fun x hx hc ↦ hgclr m (by omega) _ hBm x hx hc)
        (fun x hx hc q hq ↦ hgR m (by omega) x hx hc q (hRm q hq).1 (hRm q hq).2)
        (hreg m (by omega)) _ hρ IH
      rw [hpw', hp] at hS
      rw [qpeRecs, qpeRun, ← hp, List.append_assoc]
      rw [hp]
      exact hS

end Loop

#verify_clean qpeRecs_mem
#verify_clean c_eval_qpeLoop
#verify_clean qpeRun_psd
#verify_clean qpe_loop

end FormalRV.Audit.Shared.Semiclassical
