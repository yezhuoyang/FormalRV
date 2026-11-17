import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.Lookup

/-!
# The first window is exact

The first window of `ionq` is the lookup `iqQrom2(w0, …)` on the exponent window wires.  Its
lowered command computes on words (`Lookup.qrom2_computes`): each Kraus operator is zero on the
words with clear ancillas and records, or sends each of them to `(√2/2)^(2^w0 − 1)` times the
word with the two output registers XORed by the tables' entries at the address and the records
set to the operator's outcomes.

`first_exact`: so the window is exact (`Blocks/Exact.ExactWindow`) for every model that reads
those words (`Contracts.IqFirst`): the coefficient of an operator is `(√2/2)^(2^w0 − 1)` or zero,
its rest the model's function of its outcomes.

`iqContracts_exact`: the named contracts (`Contracts.IqContracts`) give what the program's proof
uses (`Contracts.IqExact`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.IonQ.Compilation.Exact

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (krausList Computes Word)
open FormalRV.Audit.IonQ.Compilation
open FormalRV.Audit.IonQ.Compilation.Admission
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.IonQ.Driver (iqQ iqR0 iqNE iqRb iqXw iqAnc iqCtl firstCall IqWin IqModel
  IqFirst IqContracts IqExact firstBits iqWid)
open FormalRV.Audit.Shared.Semiclassical (ExactWindow blkWord blkWord_bit)
open GEWordContract (word)
open FormalRV.Symbolic (tableOf)

/-- The value of a register whose wires hold the low bits of a number. -/
theorem bitsVal_eq_mod {f : Word} {b a : Nat} :
    ∀ d, (∀ i < d, f (b + i) = a.testBit i) → bitsVal f b d = a % 2 ^ d
  | 0, _ => by simp [bitsVal, Nat.mod_one]
  | d + 1, h => by
      simp only [bitsVal]
      rw [bitsVal_eq_mod d (fun i hi ↦ h i (by omega)), h d (by omega), Nat.mod_pow_succ,
        Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ d) with h0 | h1
      · simp [h0]
      · simp [h1]

/-- The Kraus operator `K` is the branch of the first lookup with the outcomes `o`. -/
def FirstBranch (dim : Nat) (ae : ArrEnv) (v : String → Nat) (K : Square dim) (o : Nat → Bool) :
    Prop :=
  ∀ f, QromPre (v "w0") (iqAnc v) (iqQ v) f →
    K * f_to_vec dim f = (Real.sqrt 2 / 2 : ℂ) ^ (2 ^ v "w0" - 1) •
      f_to_vec dim (qromWord ae (v "w0") (v "nb") (iqXw v) (v "nb" + 1) 0 (iqCtl v) 0 0 (iqQ v)
        o f)

set_option maxHeartbeats 2000000 in
/-- **The first window is exact** for every model that reads the first lookup's words, at every
parameter point whose values meet the clauses of the row's `requires`. -/
theorem first_exact {δ : Type} (dim : Nat) (ae : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (hv : ∀ s, s ≠ "dim" → (GExpr.var s).eval env0 ae = v s) (A : IqAdm v)
    (hdim : iqR0 v + iqNE v ≤ dim) (mdl : IqModel δ) (hF : IqFirst dim ae v mdl) :
    ∃ M : BaseCom dim, GAt iqGadgets ae dim env0 0 (firstCall v) M ∧ IqWin v mdl 0 M := by
  have hQD : iqQ v ≤ iqR0 v := Nat.le_add_right _ _
  have hR0 : iqR0 v ≤ dim := by omega
  have hx : iqXw v = 3 * v "nb" + 9 + 2 * v "gM" := rfl
  have han : iqAnc v = iqXw v + v "w0" := rfl
  have hct : iqCtl v = iqXw v + 2 * v "w0" := rfl
  have hq : iqQ v = iqXw v + 1 + 2 * v "w0" := by
    show 3 * v "nb" + 10 + 2 * v "gM" + 2 * v "w0" = 3 * v "nb" + 9 + 2 * v "gM" + 1 + 2 * v "w0"
    omega
  have hr0 : iqR0 v = iqQ v + iqRb v := rfl
  have hrb : iqRb v = 2 ^ v "w0" - 1 + v "nWin" * v "bAff" := rfl
  have hp0 : 1 ≤ 2 ^ v "w0" := Nat.one_le_two_pow
  obtain ⟨C, hC, -, -⟩ := call_window (iqQ v) (iqR0 v) dim ae hQD hR0
    (calls_contracts_of (iqR0 v) ae v env0 (fun s h _ ↦ hv s h) A le_rfl).1
  refine ⟨C, lit_gAt ae dim "iqQrom2" (by decide) _ env0 0 C hC, ?_⟩
  have hcomp := qrom2_computes ae (iqQ v) (iqR0 v) hR0 (v "w0") env0 _ (v "nb") (iqXw v)
    (iqAnc v) (v "nb" + 1) 0 (iqCtl v) 0 0 (iqQ v) (by simp [nexpr_eval])
    (by simp only [preQrom, Disj, Off]; omega) (by simp only [Disj]; omega)
    (by simp only [Disj]; omega) (by simp only [Disj]; omega) C hC
  obtain ⟨ρ, hρ⟩ := hF.reads
  obtain ⟨out, hout⟩ : ∃ out : Square dim → Nat → Bool,
      ∀ K, (∃ o, FirstBranch dim ae v K o) → FirstBranch dim ae v K (out K) := by
    classical
    exact ⟨fun K ↦ if h : ∃ o, FirstBranch dim ae v K o then Classical.choose h else fun _ ↦ false,
      fun K h ↦ by simp only [dif_pos h]; exact Classical.choose_spec h⟩
  classical
  refine ⟨fun K ↦ ρ (out K),
    fun K ↦ if ∃ o, FirstBranch dim ae v K o then (Real.sqrt 2 / 2 : ℂ) ^ (2 ^ v "w0" - 1) else 0,
    ?_⟩
  intro K hK a ha z hz hcan hcl hG
  have ha' : a < 2 ^ v "w0" := ha
  -- the word before: the exponent value on the window wires, the readout's records clear
  obtain ⟨f, hf⟩ : ∃ f : Word,
      f = Nat.testBit (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z) := ⟨_, rfl⟩
  have hfw : ∀ w, f w = if iqR0 v ≤ w ∧ w < iqR0 v + iqNE v then false
      else if iqXw v ≤ w ∧ w < iqXw v + v "w0" then a.testBit (w - iqXw v) else z.testBit w :=
    fun w ↦ by rw [hf, blkWord_bit]; simp
  have hzc : ∀ w, (iqR0 v ≤ w ∧ w < iqR0 v + iqNE v) ∨ (iqXw v ≤ w ∧ w < iqXw v + v "w0") →
      z.testBit w = false := by
    intro w hw
    have h := congrArg (fun n ↦ n.testBit w) hcan
    simp only [blkWord_bit] at h
    rw [← h]
    by_cases h1 : iqR0 v ≤ w ∧ w < iqR0 v + iqNE v
    · rw [if_pos h1]
      exact Nat.zero_testBit _
    · rw [if_neg h1, if_pos (hw.resolve_left h1)]
      exact Nat.zero_testBit _
  obtain ⟨hca, hcr⟩ := hF.clean z hcl
  have hP : QromPre (v "w0") (iqAnc v) (iqQ v) f := by
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hfw, if_neg (by omega), if_neg (by omega)]
      exact hca i hi
    · rw [hfw, if_neg (by omega), if_neg (by omega)]
      exact hcr j hj
  have hword : word dim (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z) = f_to_vec dim f := by
    rw [hf]
    rfl
  -- the word after
  obtain ⟨z', hz'lt, hz'bits⟩ : ∃ z' < 2 ^ dim,
      ∀ w < dim, z'.testBit w = firstBits ae v (out K) a z w :=
    ⟨Nat.ofBits fun i : Fin dim ↦ firstBits ae v (out K) a z i, Nat.ofBits_lt_two_pow _,
      fun w hw ↦ Nat.testBit_ofBits_lt _ w hw⟩
  have hcan' : blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z' = z' := by
    refine Nat.eq_of_testBit_eq fun w ↦ ?_
    rw [blkWord_bit]
    by_cases hR : iqR0 v ≤ w ∧ w < iqR0 v + iqNE v
    · rw [if_pos hR, Nat.zero_testBit, hz'bits w (by omega)]
      simp only [firstBits]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact (hzc w (Or.inl hR)).symm
    · rw [if_neg hR]
      by_cases hX : iqXw v ≤ w ∧ w < iqXw v + v "w0"
      · rw [if_pos hX, Nat.zero_testBit, hz'bits w (by omega)]
        simp only [firstBits]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact (hzc w (Or.inr hX)).symm
      · rw [if_neg hX]
  obtain ⟨m1, m2, m3⟩ := hρ (out K) a z z' ha' hz hcan hcl hG hz'lt hz'bits
  refine ⟨z', hz'lt, hcan', m1, m2, m3, ?_⟩
  beta_reduce
  rw [hword]
  by_cases hb : ∃ o, FirstBranch dim ae v K o
  · rw [hout K hb f hP, if_pos hb]
    congr 1
    show _ = f_to_vec dim (Nat.testBit (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z'))
    refine f_to_vec_congr dim _ _ fun w hw ↦ ?_
    have hbv : bitsVal f (iqXw v) (v "w0") = a := by
      rw [bitsVal_eq_mod (v "w0") (fun i hi ↦ by
        rw [hfw, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]),
        Nat.mod_eq_of_lt ha']
    have hfc : f (iqCtl v) = z.testBit (iqCtl v) := by
      rw [hfw, if_neg (by omega), if_neg (by omega)]
    rw [blkWord_bit, hz'bits w hw]
    simp only [qromWord, xorWord, firstBits, hbv, hfc, Nat.zero_add, Nat.zero_le, true_and,
      Nat.sub_zero, Nat.zero_testBit]
    rw [hfw w]
    by_cases hR : iqR0 v ≤ w ∧ w < iqR0 v + iqNE v
    · have hrec : ¬ (iqQ v ≤ w ∧ w < iqQ v + (2 ^ v "w0" - 1)) := by omega
      have ho1 : ¬ (v "nb" + 1 ≤ w ∧ w < v "nb" + 1 + v "nb") := by omega
      have ho2 : ¬ w < v "nb" := by omega
      simp only [hR, hrec, ho1, ho2, if_true, if_false]
    · by_cases hX : iqXw v ≤ w ∧ w < iqXw v + v "w0"
      · have hrec : ¬ (iqQ v ≤ w ∧ w < iqQ v + (2 ^ v "w0" - 1)) := by omega
        have ho1 : ¬ (v "nb" + 1 ≤ w ∧ w < v "nb" + 1 + v "nb") := by omega
        have ho2 : ¬ w < v "nb" := by omega
        simp only [hR, hX, hrec, ho1, ho2, if_true, if_false]
      · by_cases hrec : iqQ v ≤ w ∧ w < iqQ v + (2 ^ v "w0" - 1)
        · simp only [hR, hX, hrec, if_true, if_false]
        · by_cases ho1 : v "nb" + 1 ≤ w ∧ w < v "nb" + 1 + v "nb"
          · simp only [hR, hX, hrec, ho1, if_true, if_false]
          · by_cases ho2 : w < v "nb"
            · simp only [hR, hX, hrec, ho1, ho2, if_true, if_false]
            · simp only [hR, hX, hrec, ho1, ho2, if_true, if_false]
  · rw [(hcomp K hK).resolve_right hb f hP, if_neg hb, zero_smul]

/-- **The named contracts give what the program's proof uses**: the first window's exactness
from the model's reading of the first lookup's words, and the point additions' windows, which
exist (`Callees.iq_windows_ok`). -/
theorem iqContracts_exact {δ : Type} (dim : Nat) (ae : ArrEnv) (env0 : VarEnv)
    (v : String → Nat) (hv : ∀ s, s ≠ "dim" → (GExpr.var s).eval env0 ae = v s) (A : IqAdm v)
    (hdim : iqR0 v + iqNE v ≤ dim) (mdl : IqModel δ) (h : IqContracts dim ae env0 v mdl) :
    IqExact dim ae env0 v mdl :=
  { first := first_exact dim ae env0 v hv A hdim mdl h.first
    add := fun m hm ↦ by
      obtain ⟨M, hM, -⟩ :=
        (iq_windows_ok dim ae env0 v hv A (Nat.le_trans (Nat.le_add_right _ _) hdim)).add m hm
      exact ⟨M, hM, h.add m hm M hM⟩
    init := h.init
    inj := h.inj }

#verify_clean bitsVal_eq_mod
#verify_clean first_exact
#verify_clean iqContracts_exact

end FormalRV.Audit.IonQ.Compilation.Exact
