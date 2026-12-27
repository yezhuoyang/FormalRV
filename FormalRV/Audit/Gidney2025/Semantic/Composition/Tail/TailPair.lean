import FormalRV.Audit.Gidney2025.Semantic.Composition.Tail.TailFramedRow
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimePair

/-!
# Framed `tailAfterPrimes` row on a pair of members

This module proves `t_pair`: the framed `tailAfterPrimes` row on a pair of its members. Polarized over
its amplitude table, the tail moves the pair of input labels to the pair of output labels once its
records `tR` are forgotten. `t_in_col` and `t_out_col` read the `assumes` and `ensures` family columns,
and `t_rest` shows that the `ensures` leaves exactly the tail's records unnamed.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TailFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareTailRow (Layout tailWidth calleeValues)
open OnePrimeFramed (ampC ampC_lookup)
open HoareOnePrimeCoherent (famCol family_pair)
open HoareDlogTables (Tables)

theorem trow_amp_free : OnePrimeFramed.Subst.okP gDefs [] [] [] trow.requires = true := by
  decide

/-- the tail's records -/
def tR (v : String → Nat) : List Nat :=
  (List.range (v "dim")).filter (fun q ↦ decide (v "cb" ≤ q ∧ q < v "cb" + tailWidth v))

/-- a member's amplitude index -/
def tEnc (v : String → Nat) (x : Nat × Nat) : Nat := x.1 + 2 ^ v "dim" * x.2

theorem tEnc_inj (v : String → Nat) :
    ∀ p ∈ TS v, ∀ q ∈ TS v, tEnc v p = tEnc v q → p = q := by
  rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq h
  rw [mem_TS] at hp hq
  simp only [tEnc] at h hp hq
  have hd := Nat.two_pow_pos (v "dim")
  have e1 : p1 = q1 := by
    have := congrArg (· % 2 ^ v "dim") h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] using! this
  have e2 : p2 = q2 := by
    have := congrArg (· / 2 ^ v "dim") h
    simpa [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hp.1, Nat.div_eq_of_lt hq.1] using! this
  rw [e1, e2]

section pair
variable (F : Nat) (c : Ctx) (v : String → Nat) (TT : Tables) (aenv : ArrEnv) (tb : Nat → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT : TT.At c)
  (hr : SProp'.holds gDefs (rowFuel F v) c trow.requires)
include hv hr

omit hv in
theorem hr_ampT (α : ℕ → ℂ) : SProp'.holds gDefs (rowFuel F v) (ampC c α) trow.requires :=
  (OnePrimeFramed.holds_ampC _ c α _ trow_amp_free).mpr hr

theorem layout_of_row : Layout v :=
  HoareTailRow.layout_of_requires _ c v hv (req_old _ c hr)

/-- the `ensures` leaves exactly the tail's records unnamed -/
theorem t_rest (α : ℕ → ℂ) :
    restWires (v "dim") (Ket.wires gDefs (rowFuel F v) (ampC c α) (tfam tOut)) = tR v := by
  have h := layout_of_row F c v hv hr
  have hva : ∀ s, (ampC c α).lookupVar s = (v s : ℂ) := fun s ↦ hv s
  unfold restWires tR
  refine List.filter_congr (fun q hq ↦ ?_)
  rw [List.mem_range] at hq
  simp only [decide_eq_decide]
  constructor
  · intro hno
    by_contra hin
    apply hno
    exact tfam_wires_of _ _ v hva tOut q
      ((tOut_mem _ _ v (valuesZY _ v hva 0 0) h q).mpr ⟨hq, hin⟩)
  · intro hin hm
    obtain ⟨a, b, hx⟩ := tfam_wires_sub _ _ tOut q hm
    exact ((tOut_mem _ _ v (valuesZY _ v hva a b) h q).mp hx).2 hin

include hT in
/-- the `assumes` family column -/
theorem t_in_col (α : ℕ → ℂ) :
    Ket.toVec gDefs (rowFuel F v) (ampC c α) (v "dim") (tfam tIn) =
      famCol (v "dim") (TS v) (tEnc v) (tl TT v (arrAt aenv "Tanf") 0) α := by
  have h := layout_of_row F c v hv hr
  have hva : ∀ s, (ampC c α).lookupVar s = (v s : ℂ) := fun s ↦ hv s
  rw [tfam_vector _ _ v hva tIn rfl]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  obtain ⟨z, y⟩ := x
  have hx' := (mem_TS v (z, y)).mp hx
  have vals := valuesZY _ v hva (z : ℂ) (y : ℂ)
  rw [tin_basis _ (mctx _ (z, y)) v TT vals h (arrAt aenv "Tanf") z y (mctx_z _ (z, y))
    (mctx_y _ (z, y)) hx'.1 ?_]
  · simp only [tamp, tEnc, ampC_lookup]
  have e := HoareDlogAfter.dlogAfter_app_value (v "P")
    (F + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 1) (mctx (ampC c α) (z, y)) (.var "P")
    (.var "y") (v "P") (v "mx") (v "D") (v "w1") (v "W1") y TT hT
    (vals "P" (by decide) (by decide) (by decide)) (vals "mx" (by decide) (by decide) (by decide))
    (vals "D" (by decide) (by decide) (by decide)) (vals "w1" (by decide) (by decide) (by decide))
    (vals "W1" (by decide) (by decide) (by decide))
    (valN_var _ _ _ _ _ (vals "P" (by decide) (by decide) (by decide)))
    (valN_var _ _ _ _ _ (mctx_y _ (z, y)))
  have hf : F + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 1 + 2 * v "P" + v "W1" +
      v "w1" + 10 = rowFuel F v := by
    unfold rowFuel HoareTailRow.tailFuel HoareLoop1LookupAgreement.fuel; omega
  rw [hf] at e
  exact e

include ht hT in
/-- the `ensures` family column -/
theorem t_out_col (α : ℕ → ℂ) :
    Ket.toVec gDefs (rowFuel F v) (ampC c α) (v "dim") (tfam tOut) =
      famCol (v "dim") (TS v) (tEnc v) (tl TT v (arrAt aenv "Tanf") (v "W1")) α := by
  have h := layout_of_row F c v hv hr
  have hr0 := req_old _ c hr
  have htab : TableLaw TT v (arrAt aenv "Tanf") := fun j addr hj ha ↦
    HoareTailRow.tail_table _ c v hv hr0 _ ht TT hT j addr hj ha
  have hva : ∀ s, (ampC c α).lookupVar s = (v s : ℂ) := fun s ↦ hv s
  rw [tfam_vector _ _ v hva tOut rfl]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  obtain ⟨z, y⟩ := x
  have hx' := (mem_TS v (z, y)).mp hx
  rw [tout_basis _ (mctx _ (z, y)) v TT (valuesZY _ v hva (z : ℂ) (y : ℂ)) h (arrAt aenv "Tanf") z y
    (mctx_z _ (z, y)) (mctx_y _ (z, y)) hx'.1 (dl_zero c v TT aenv h hv ht hT htab 0 y hx'.2)]
  simp only [tamp, tEnc, ampC_lookup]

include ht hT in
/-- the framed `tailAfterPrimes` row on a pair of its members -/
theorem t_pair (p q : Nat × Nat) (hp : p ∈ TS v) (hq : q ∈ TS v) :
    forgetRest (v "dim") (tR v) (c_eval (HoareTailRow.command v aenv tb)
        (outerOf (v "dim") (tl TT v (arrAt aenv "Tanf") 0 p) (tl TT v (arrAt aenv "Tanf") 0 q))) =
      forgetRest (v "dim") (tR v) (outerOf (v "dim") (tl TT v (arrAt aenv "Tanf") (v "W1") p)
        (tl TT v (arrAt aenv "Tanf") (v "W1") q)) :=
  family_pair trow gDefs (rowFuel F v) (v "dim") (ampC c) (HoareTailRow.command v aenv tb)
    { ket := tfam tIn } { ket := tfam tOut } (tR v) trow_assumes trow_ensures rfl rfl (TS v)
    (tEnc v) (tEnc_inj v) (tl TT v (arrAt aenv "Tanf") 0) (tl TT v (arrAt aenv "Tanf") (v "W1"))
    (t_in_col F c v TT aenv hv hT hr) (t_out_col F c v TT aenv hv ht hT hr) (t_rest F c v hv hr)
    (fun α ↦ tail_blockAt F (ampC c α) v TT aenv tb (fun s ↦ hv s) (fun n ↦ ht n) hT
      (hr_ampT F c v hr α)) p q hp hq

end pair

end FormalRV.Audit.Gidney2025.TailFramed
