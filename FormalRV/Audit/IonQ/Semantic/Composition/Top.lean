import FormalRV.Audit.IonQ.Semantic.Composition.Lower
import FormalRV.QParamSpec.Basis.Readout.ReadoutRecordFrame

/-!
# The success bound of `ionq`, from the callees' contracts

`iq_top_success`: over the choices `ω` of the masks (the arrays `aenv ω` the program reads), with
weights `w ω`, if the two callees lower to windows that preserve trace, avoid the readout's
records and read the exponent wires as controls (`Contracts.WinOK`, which
`Compilation/Callees.iq_windows_ok` proves) and are exact on their admitted inputs for integer
models `mdl ω` (`Contracts.IqExact`, which `Compilation/Exact/Addition.iqContracts_exact`
derives from the named premise `Compilation/Exact/Contracts.IqContracts`, a statement about
words), the data after the windows determines the group element on the pairs of scalars
with every window exact (`hcurve`), and every pair has an inexact window with probability at most
`p` over the masks, then the parsed program eventually lowers under each `ω` to a command `C ω`,
and from `|0…0⟩` the readout's records hold a good pair with expected probability at least

    (max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²

The probability is of the records `c[iqRb, iqRb + w0 + nWin·wWin)`: the first `nb + 1` read as the
first outcome, the others as the second (`Success.outWord`); a pair is good when both outcomes are
one of the two estimates on either side of the phases of a character
(`Shor.DiscreteLog.Good`).

The statement is about the family of programs, not about one: under one choice of masks the bound
is only `(max 0 (√… − 2√β))²`, `β` the fraction of failing pairs.

What it uses: the program's lowering (`Lower.prog_lower`, `c_eval_iqProgCom`), the flag's flip on
`|0…0⟩` (`flag_flip`), the last flip not seen by the records (`read_after_flip`), and
`Success.exact_controls_good`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.IonQ.Driver

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Descent.Passes (GAt)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets iqProgram)
open FormalRV.Audit.Shared.Semiclassical
open FormalRV.Audit.IonQ.Success
open FormalRV.Shor.DiscreteLog
open GEWordContract (Vec word)
open Matrix

/-! ## The two flips of the flag -/

/-- The flip of a wire on `|0…0⟩`. -/
theorem flag_flip (dim q : Nat) (hq : q < dim) :
    c_eval (Com.embedU (BaseUCom.X q)) (word dim 0 * (word dim 0)ᴴ) =
      word dim (2 ^ q) * (word dim (2 ^ q))ᴴ := by
  have h := FormalRV.QParamSpec.BasisRail.c_eval_x_basis dim q hq (Nat.testBit 0)
  have hf : update (Nat.testBit 0) q (!Nat.testBit 0 q) = Nat.testBit (2 ^ q) := by
    funext j
    by_cases hj : j = q
    · subst hj
      simp [update]
    · have hj' : ¬ q = j := fun h ↦ hj h.symm
      simp [update, hj, hj']
  rw [hf] at h
  exact h

/-- A flip of a wire off a band is not seen by the band's reading. -/
theorem read_after_flip (dim q : Nat) (hq : q < dim) (ws : List Nat) (hdis : ∀ w ∈ ws, w ≠ q)
    (y : Nat) (ρ : DensityMat dim) :
    bandReadsProb dim ws y (c_eval (Com.embedU (BaseUCom.X q)) ρ) = bandReadsProb dim ws y ρ := by
  rw [← FormalRV.QParamSpec.BasisReadoutRecordFrame.bandReadsProb_xConj_eq dim ws y q hq hdis ρ]
  congr 1
  show uc_eval (BaseUCom.X q) * ρ * (uc_eval (BaseUCom.X q))ᴴ = pad_u dim q σx * ρ * pad_u dim q σx
  rw [uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]

/-- The word after the flag's flip has clear exponent wires and records. -/
theorem flag_canonical (v : String → Nat) (nE : Nat) :
    blkWord (iqXw v) (v "w0") (iqR0 v) nE 0 0 (2 ^ iqCtl v) = 2 ^ iqCtl v := by
  refine Nat.eq_of_testBit_eq fun q ↦ ?_
  rw [blkWord_bit]
  have hc : iqCtl v = iqXw v + 2 * v "w0" := rfl
  have hR : iqR0 v = iqCtl v + 1 + iqRb v := by
    show 3 * v "nb" + 10 + 2 * v "gM" + 2 * v "w0" + iqRb v =
      3 * v "nb" + 9 + 2 * v "gM" + 2 * v "w0" + 1 + iqRb v
    omega
  by_cases h1 : iqR0 v ≤ q ∧ q < iqR0 v + nE
  · rw [ite_eq_left h1, Nat.zero_testBit, Nat.testBit_two_pow]
    symm
    simp only [decide_eq_false_iff_not]
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : iqXw v ≤ q ∧ q < iqXw v + v "w0"
    · rw [ite_eq_left h2, Nat.zero_testBit, Nat.testBit_two_pow]
      symm
      simp only [decide_eq_false_iff_not]
      omega
    · rw [ite_eq_right h2]

/-! ## The exact pairs of a model -/

/-- Every window is exact on the pair of scalars `e`, along the data it meets. -/
def iqExact {δ : Type} (v : String → Nat) (mdl : IqModel δ)
    (e : Pair (iqNA v) (iqNE v - iqNA v)) : Prop :=
  trExact (iqWid v) mdl.G mdl.nx (mdl.dat (2 ^ iqCtl v)) (v "nWin" + 1)
    (expWord (iqNA v) (iqNE v - iqNA v) e)

/-- The data after the windows on the pair of scalars `e`. -/
def iqData {δ : Type} (v : String → Nat) (mdl : IqModel δ)
    (e : Pair (iqNA v) (iqNE v - iqNA v)) : δ :=
  trData (iqWid v) mdl.nx (mdl.dat (2 ^ iqCtl v)) (v "nWin" + 1)
    (expWord (iqNA v) (iqNE v - iqNA v) e)

/-! ## The bound -/

open scoped Classical in
/-- **The success bound for windows meeting their contracts.**  For each choice `ω` of the masks,
windows `M ω k` that meet `WinOK` and, for the model `mdl ω`, `IqWin`; the word after the flag's
flip is clean and a word is determined by its data and its rest.  The lowered programs
`iqProgCom … (M ω)` read a good pair with expected probability at least
`(max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²`. -/
theorem iq_windows_success {Ω : Type*} [Fintype Ω] {δ : Type} [DecidableEq δ]
    (r d : Nat) (hr : 0 < r) (v : String → Nat)
    (hww : v "wWin" ≤ v "w0") (hn2 : v "nb" + 2 ≤ iqNE v) (hn : iqNE v ≤ 2 * (v "nb" + 1))
    (hdim : iqR0 v + iqNE v ≤ v "dim")
    (mdl : Ω → IqModel δ) (M : Ω → Nat → BaseCom (v "dim"))
    (hW : ∀ ω, ∀ k < v "nWin" + 1, WinOK v (M ω k))
    (hP : ∀ ω, ∀ k < v "nWin" + 1, IqWin v (mdl ω) k (M ω k))
    (hinit : ∀ ω, (mdl ω).Cl 0 (2 ^ iqCtl v))
    (hinj : ∀ ω, ∀ z z', z < 2 ^ v "dim" → z' < 2 ^ v "dim" →
      blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z = z →
      blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z' = z' →
      (mdl ω).dat z = (mdl ω).dat z' → (mdl ω).rest z = (mdl ω).rest z' → z = z')
    (hcurve : ∀ ω, ∀ e e' : Pair (iqNA v) (iqNE v - iqNA v),
      iqExact v (mdl ω) e → iqExact v (mdl ω) e' →
      (iqData v (mdl ω) e = iqData v (mdl ω) e' ↔
        (e.1.val + d * e.2.val) % r = (e'.1.val + d * e'.2.val) % r))
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (p : ℝ)
    (hp : ∀ e : Pair (iqNA v) (iqNE v - iqNA v),
      ∑ ω, w ω * (if iqExact v (mdl ω) e then 0 else 1) ≤ p) :
    (max 0 (Real.sqrt (((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2) - 2 * p)) ^ 2 ≤
      ∑ ω, w ω * ∑ y ∈ goodOutcomes r d (iqNA v) (iqNE v - iqNA v),
        (bandReadsProb (v "dim") ((List.range (iqNE v)).map (fun j ↦ iqR0 v + j))
          (outWord (iqNA v) (iqNE v - iqNA v) y)
          (c_eval (iqProgCom (v "dim") v (M ω))
            (word (v "dim") 0 * (word (v "dim") 0)ᴴ))).re := by
  have hNA : iqNA v = v "nb" + 1 := rfl
  have hNE : iqNE v = iqNA v + (iqNE v - iqNA v) := by omega
  have hc : iqCtl v = iqXw v + 2 * v "w0" := rfl
  have hR : iqR0 v = iqCtl v + 1 + iqRb v := by
    show 3 * v "nb" + 10 + 2 * v "gM" + 2 * v "w0" + iqRb v =
      3 * v "nb" + 9 + 2 * v "gM" + 2 * v "w0" + 1 + iqRb v
    omega
  have hctl : iqCtl v < v "dim" := by omega
  -- the windows' coefficients and rests
  have hrc : ∀ ω k, ∃ (rs : Square (v "dim") → Nat → Nat) (cf : Square (v "dim") → ℂ),
      k < v "nWin" + 1 →
      ExactWindow (v "dim") (iqXw v) (v "w0") (iqR0 v) (iqNA v + (iqNE v - iqNA v)) (M ω k)
        (iqWid v k) (mdl ω).dat (mdl ω).rest ((mdl ω).Cl k) ((mdl ω).Cl (k + 1)) ((mdl ω).G k)
        ((mdl ω).nx k) rs cf := by
    intro ω k
    by_cases hk : k < v "nWin" + 1
    · obtain ⟨rs, cf, h⟩ := hP ω k hk
      exact ⟨rs, cf, fun _ ↦ by rw [← hNE]; exact h⟩
    · exact ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun h ↦ absurd h hk⟩
  choose rs cf hwin using hrc
  have hz0 : 2 ^ iqCtl v < 2 ^ v "dim" := Nat.pow_lt_pow_right (by norm_num) hctl
  have hmain := exact_controls_good r d (iqNA v) (iqNE v - iqNA v) hr (by omega) (by omega)
    (by omega) (xw := iqXw v) (wE := v "w0") (R0 := iqR0 v) (by omega)
    (by rw [← hNE]; exact hdim) (Or.inl (by omega)) M (iqWid v) (v "nWin" + 1)
    (fun k _ ↦ iqWid_le v hww k) (by rw [iqPos_last]; exact hNE)
    (fun ω k hk ↦ (hW ω k hk).tr)
    (fun ω k hk q h1 h2 ↦ (hW ω k hk).recs q h1 (by rw [hNE]; exact h2))
    (fun ω k hk ↦ (hW ω k hk).ctrl)
    (fun ω ↦ (mdl ω).dat) (fun ω ↦ (mdl ω).rest) (fun ω ↦ (mdl ω).Cl) (fun ω ↦ (mdl ω).G)
    (fun ω ↦ (mdl ω).nx) rs cf (fun ω k hk ↦ hwin ω k hk)
    (fun ω ↦ by rw [← hNE]; exact hinj ω) (2 ^ iqCtl v) hz0
    (by rw [← hNE]; exact flag_canonical v (iqNE v)) hinit hcurve w hw0 hw1 p hp
  refine le_trans hmain (le_of_eq ?_)
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  rw [c_eval_iqProgCom, flag_flip (v "dim") (iqCtl v) hctl, read_after_flip (v "dim") (iqCtl v)
    hctl _ (fun w hw ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
      omega), ← hNE]

open scoped Classical in
/-- **The success bound of `ionq`, from the callees' contracts.**  The registers are of
`nb + 1` and `w0 + nWin·wWin − (nb + 1)` bits. -/
theorem iq_top_success {Ω : Type*} [Fintype Ω] {δ : Type} [DecidableEq δ]
    (r d : Nat) (hr : 0 < r) (aenv : Ω → ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (hargs : ∀ ω name, name ≠ "dim" → (GExpr.var name).eval env0 (aenv ω) = v name)
    (hww : v "wWin" ≤ v "w0") (hn2 : v "nb" + 2 ≤ iqNE v) (hn : iqNE v ≤ 2 * (v "nb" + 1))
    (hdim : iqR0 v + iqNE v ≤ v "dim")
    (hwf : ∀ ω, IqWindows (v "dim") (aenv ω) env0 v (fun _ M ↦ WinOK v M))
    (mdl : Ω → IqModel δ) (hcon : ∀ ω, IqExact (v "dim") (aenv ω) env0 v (mdl ω))
    (hcurve : ∀ ω, ∀ e e' : Pair (iqNA v) (iqNE v - iqNA v),
      iqExact v (mdl ω) e → iqExact v (mdl ω) e' →
      (iqData v (mdl ω) e = iqData v (mdl ω) e' ↔
        (e.1.val + d * e.2.val) % r = (e'.1.val + d * e'.2.val) % r))
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (p : ℝ)
    (hp : ∀ e : Pair (iqNA v) (iqNE v - iqNA v),
      ∑ ω, w ω * (if iqExact v (mdl ω) e then 0 else 1) ≤ p) :
    ∃ C : Ω → BaseCom (v "dim"),
      (∀ ω, GAt iqGadgets (aenv ω) (v "dim") env0 0 iqProgram (C ω)) ∧
      (max 0 (Real.sqrt (((r : ℝ) - 1) / r * (8 / Real.pi ^ 2) ^ 2) - 2 * p)) ^ 2 ≤
        ∑ ω, w ω * ∑ y ∈ goodOutcomes r d (iqNA v) (iqNE v - iqNA v),
          (bandReadsProb (v "dim") ((List.range (iqNE v)).map (fun j ↦ iqR0 v + j))
            (outWord (iqNA v) (iqNE v - iqNA v) y)
            (c_eval (C ω) (word (v "dim") 0 * (word (v "dim") 0)ᴴ))).re := by
  -- the lowering under each choice of the masks
  have hlow := fun ω ↦ prog_lower (v "dim") (aenv ω) env0 v
    (fun k M ↦ WinOK v M ∧ IqWin v (mdl ω) k M) (hargs ω) ((hwf ω).and (hcon ω).toIqWindows)
  choose M hP hC using hlow
  exact ⟨fun ω ↦ iqProgCom (v "dim") v (M ω), hC,
    iq_windows_success r d hr v hww hn2 hn hdim mdl M (fun ω k hk ↦ (hP ω k hk).1)
      (fun ω k hk ↦ (hP ω k hk).2) (fun ω ↦ (hcon ω).init) (fun ω ↦ (hcon ω).inj) hcurve w hw0
      hw1 p hp⟩

#verify_clean flag_flip
#verify_clean read_after_flip
#verify_clean flag_canonical
#verify_clean iq_windows_success
#verify_clean iq_top_success

end FormalRV.Audit.IonQ.Driver
