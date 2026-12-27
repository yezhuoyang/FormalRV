import FormalRV.Audit.Gidney2025.Semantic.Composition.Tail.HoareTailRow
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohRow
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductActionConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductSpectatorAction

/-!
# Stages of the framed tail read through their callees' rows

This module reads the stages of the framed `tailAfterPrimes` through their callees' rows, each on every
admitted family: the two half power products from the `powerProduct` rows at the half widths
(`ppL_rows`, `ppH_rows`) and the two half releases from the `powerProductRelease` rows at the tail's
release records (`relL_rows`, `relH_rows`). It also derives the first loop's geometry from the tail's
(`geo_of_layout`), places the release bands inside the tail's declared records (`rel_fit`), and shows
that the tail's own readout and phase cells do nothing on clean rails and records (`mzChain_zero`,
`phaseCom_zero`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.TailFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareTailRow (Layout relBase mzBase relStride kL kH tailWidth halves_le relStride_eq)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1Coherent (trunc trunc_lt FramesIn framesIn_of_frames rows_of_reading)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto)

/-! ### The first loop's geometry, from the tail's -/

theorem geo_of_layout (v : String → Nat) (h : Layout v) : HoareLoop1Coherent.Geo v := by
  have hw : 0 < v "w1" := by have := h.half_pos; omega
  have hst := HoareLoop1Coherent.stride_eq v h.adder_width
  have hrec := h.records_fit; have hrd := h.rec_dim
  unfold tailWidth at hrec
  exact ⟨hw, h.adder_width, h.last_window, h.covers, h.exp_dlog, h.dlog_addr, h.addr_pp,
    le_trans h.pp_top h.top_cb, by omega, Nat.succ_le_of_lt Nat.lt_two_pow_self, hst⟩

/-! ### The half power products -/

/-- the low half's call values -/
def valPL (v : String → Nat) : String → Nat
  | "k" => kL v
  | s => v s

/-- the high half's call values -/
def valPH (v : String → Nat) : String → Nat
  | "k" => kH v
  | "addrBase" => v "addrBase" + kL v
  | "ppBase" => v "ppBase" + 2 ^ kL v
  | s => v s

noncomputable def ctxPL (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("k", (kL v : ℂ))] ++ c.vars }

noncomputable def ctxPH (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("k", (kH v : ℂ)), ("addrBase", ((v "addrBase" + kL v : Nat) : ℂ)),
      ("ppBase", ((v "ppBase" + 2 ^ kL v : Nat) : ℂ))] ++ c.vars }

theorem ctxPL_values (c : Ctx) (v : String → Nat) (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (ctxPL c v).lookupVar n = (valPL v n : ℂ) := by
  intro n
  by_cases hk : n = "k"
  · subst n; simp [ctxPL, valPL, Ctx.lookupVar]
  · simpa [ctxPL, valPL, Ctx.lookupVar, hk, Ne.symm hk] using! hv n

theorem ctxPH_values (c : Ctx) (v : String → Nat) (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (ctxPH c v).lookupVar n = (valPH v n : ℂ) := by
  intro n
  by_cases hk : n = "k"
  · subst n; simp [ctxPH, valPH, Ctx.lookupVar]
  by_cases ha : n = "addrBase"
  · subst n; simp [ctxPH, valPH, Ctx.lookupVar]
  by_cases hp : n = "ppBase"
  · subst n; simp [ctxPH, valPH, Ctx.lookupVar]
  · simpa [ctxPH, valPH, Ctx.lookupVar, hk, ha, hp, Ne.symm hk, Ne.symm ha, Ne.symm hp]
      using! hv n

/-- the low half's product workspace is clean -/
def PpCleanL (v : String → Nat) (f : Nat → Bool) : Prop :=
  ∀ s, s < 2 ^ kL v → f (v "ppBase" + s) = false

/-- the high half's product workspace is clean -/
def PpCleanH (v : String → Nat) (f : Nat → Bool) : Prop :=
  ∀ s, s < 2 ^ kH v → f (v "ppBase" + 2 ^ kL v + s) = false

/-- the low half power product's stage rows, from the `powerProduct` row -/
theorem ppL_rows (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (B : List Nat) :
    ∀ f g, PpCleanL v f → PpCleanL v g →
      forgetRest (v "dim") ([] ++ B) (c_eval (HoareTailRow.ppLow v) (outerOf (v "dim") f g)) =
        forgetRest (v "dim") ([] ++ B) (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
          outerOf (v "dim") (LookupPP.ppAct (kL v) (v "addrBase") (v "ppBase") (trunc (v "dim") f))
            (LookupPP.ppAct (kL v) (v "addrBase") (v "ppBase") (trunc (v "dim") g))) := by
  have hhl := halves_le v h; have := h.addr_pp; have := h.pp_dim; have hk := h.half_pos
  have hkw : kL v ≤ v "w1" := Nat.div_le_self _ _
  have p1 := Nat.two_pow_pos (kL v); have p2 := Nat.two_pow_pos (kH v)
  exact rows_of_reading (HoareTailRow.ppLow v) [] B (PpCleanL v) (fun _ ↦ 1)
    (LookupPP.ppAct (kL v) (v "addrBase") (v "ppBase"))
    (fun b Fm hF ↦ by
      rw [forgetRest_nil, forgetRest_nil]
      refine (HoareProductActionConsume.compute_on_action F (ctxPL c v) (valPL v)
          (ctxPL_values c v hv) (by change 0 < kL v; unfold kL; omega)
          (by change v "addrBase" + kL v ≤ v "ppBase"; omega)
          (by change v "ppBase" + 2 ^ kL v ≤ v "dim"; omega) Finset.univ b Fm
          (fun z _ s hs ↦ hF z s hs) (HoareTailRow.ppLow v)
          (HoareLeafContracts.powerProduct_block F (ctxPL c v) (valPL v)
            (ctxPL_values c v hv))).trans ?_
      simp only [mul_one]
      rfl)
    (fun f hf s hs ↦ by
      rw [trunc_lt (dim := v "dim") (q := v "ppBase" + s) f (by omega)]; exact hf s hs)
    (fun _ ↦ rfl)

/-- the high half power product's stage rows, from the `powerProduct` row -/
theorem ppH_rows (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (B : List Nat) :
    ∀ f g, PpCleanH v f → PpCleanH v g →
      forgetRest (v "dim") ([] ++ B) (c_eval (HoareTailRow.ppHigh v) (outerOf (v "dim") f g)) =
        forgetRest (v "dim") ([] ++ B) (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
          outerOf (v "dim") (LookupPP.ppAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v)
              (trunc (v "dim") f))
            (LookupPP.ppAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v)
              (trunc (v "dim") g))) := by
  have hhl := halves_le v h; have := h.addr_pp; have := h.pp_dim; have hk := h.half_pos'
  have hs : kL v + kH v = v "w1" := by unfold kL kH; omega
  have p1 := Nat.two_pow_pos (kL v); have p2 := Nat.two_pow_pos (kH v)
  exact rows_of_reading (HoareTailRow.ppHigh v) [] B (PpCleanH v) (fun _ ↦ 1)
    (LookupPP.ppAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v))
    (fun b Fm hF ↦ by
      rw [forgetRest_nil, forgetRest_nil]
      refine (HoareProductActionConsume.compute_on_action F (ctxPH c v) (valPH v)
          (ctxPH_values c v hv) (by change 0 < kH v; unfold kH; omega)
          (by change v "addrBase" + kL v + kH v ≤ v "ppBase" + 2 ^ kL v; omega)
          (by change v "ppBase" + 2 ^ kL v + 2 ^ kH v ≤ v "dim"; omega) Finset.univ b Fm
          (fun z _ s hs ↦ hF z s hs) (HoareTailRow.ppHigh v)
          (HoareLeafContracts.powerProduct_block F (ctxPH c v) (valPH v)
            (ctxPH_values c v hv))).trans ?_
      simp only [mul_one]
      rfl)
    (fun f hf s hs ↦ by
      rw [trunc_lt (dim := v "dim") (q := v "ppBase" + 2 ^ kL v + s) f (by omega)]
      exact hf s hs)
    (fun _ ↦ rfl)

/-! ### The half releases -/

def valRL (v : String → Nat) (j : Nat) : String → Nat
  | "k" => kL v
  | "cb" => relBase v j
  | s => v s

def valRH (v : String → Nat) (j : Nat) : String → Nat
  | "k" => kH v
  | "addrBase" => v "addrBase" + kL v
  | "ppBase" => v "ppBase" + 2 ^ kL v
  | "cb" => relBase v j + 2 ^ kL v - kL v - 1
  | s => v s

noncomputable def ctxRL (c : Ctx) (v : String → Nat) (j : Nat) : Ctx :=
  { c with vars := [("k", (kL v : ℂ)), ("cb", (relBase v j : ℂ))] ++ c.vars }

noncomputable def ctxRH (c : Ctx) (v : String → Nat) (j : Nat) : Ctx :=
  { c with vars := [("k", (kH v : ℂ)), ("addrBase", ((v "addrBase" + kL v : Nat) : ℂ)),
      ("ppBase", ((v "ppBase" + 2 ^ kL v : Nat) : ℂ)),
      ("cb", ((relBase v j + 2 ^ kL v - kL v - 1 : Nat) : ℂ))] ++ c.vars }

theorem ctxRL_values (c : Ctx) (v : String → Nat) (j : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (ctxRL c v j).lookupVar n = (valRL v j n : ℂ) := by
  intro n
  by_cases hk : n = "k"
  · subst n; simp [ctxRL, valRL, Ctx.lookupVar]
  by_cases hc : n = "cb"
  · subst n; simp [ctxRL, valRL, Ctx.lookupVar]
  simpa [ctxRL, valRL, Ctx.lookupVar, hk, hc, Ne.symm hk, Ne.symm hc] using! hv n

theorem ctxRH_values (c : Ctx) (v : String → Nat) (j : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (ctxRH c v j).lookupVar n = (valRH v j n : ℂ) := by
  intro n
  by_cases hk : n = "k"
  · subst n; simp [ctxRH, valRH, Ctx.lookupVar]
  by_cases ha : n = "addrBase"
  · subst n; simp [ctxRH, valRH, Ctx.lookupVar]
  by_cases hp : n = "ppBase"
  · subst n; simp [ctxRH, valRH, Ctx.lookupVar]
  by_cases hc : n = "cb"
  · subst n; simp [ctxRH, valRH, Ctx.lookupVar]
  simpa [ctxRH, valRH, Ctx.lookupVar, hk, ha, hp, hc, Ne.symm hk, Ne.symm ha, Ne.symm hp,
    Ne.symm hc] using! hv n

/-- the low release's admission: the products of the low address half, clean records -/
def RelAdmL (v : String → Nat) (j : Nat) (f : Nat → Bool) : Prop :=
  (∀ s, s < 2 ^ kL v → f (v "ppBase" + s) =
    ppUpto (HoareProductSuperpositionConsume.canonical (valRL v j) "cb" f).2 s (kL v)) ∧
  ∀ q, relBase v j ≤ q → q < relBase v j + (2 ^ kL v - kL v - 1) → f q = false

/-- the high release's admission -/
def RelAdmH (v : String → Nat) (j : Nat) (f : Nat → Bool) : Prop :=
  (∀ s, s < 2 ^ kH v → f (v "ppBase" + 2 ^ kL v + s) =
    ppUpto (HoareProductSuperpositionConsume.canonical (valRH v j) "cb" f).2 s (kH v)) ∧
  ∀ q, relBase v j + 2 ^ kL v - kL v - 1 ≤ q →
    q < relBase v j + 2 ^ kL v - kL v - 1 + (2 ^ kH v - kH v - 1) → f q = false

/-- the release bands of window `j` lie inside the tail's declared records -/
theorem rel_fit (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    relBase v j + relStride v ≤ v "dim" := by
  have hrf := h.records_fit; have hrd := h.rec_dim
  unfold tailWidth at hrf
  unfold relBase mzBase
  have : j * relStride v + relStride v ≤ v "W1" * relStride v := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

theorem rel_after_pp (v : String → Nat) (h : Layout v) (j : Nat) :
    v "ppBase" + 2 ^ v "w1" ≤ relBase v j := by
  have := h.pp_top; have := h.top_cb
  unfold relBase mzBase; omega

/-- the low half release's stage rows, from the `powerProductRelease` row -/
theorem relL_rows (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (j : Nat) (hj : j < v "W1") (B : List Nat) :
    ∀ f g, RelAdmL v j f → RelAdmL v j g →
      forgetRest (v "dim")
          (HoareAddNoCarryCoherent.recs (relBase v j) (2 ^ kL v - kL v - 1) ++ B)
          (c_eval (HoareTailRow.relLow v j) (outerOf (v "dim") f g)) =
        forgetRest (v "dim")
          (HoareAddNoCarryCoherent.recs (relBase v j) (2 ^ kL v - kL v - 1) ++ B)
          (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
            outerOf (v "dim") (LookupPP.relAct (kL v) (v "addrBase") (v "ppBase")
                (trunc (v "dim") f))
              (LookupPP.relAct (kL v) (v "addrBase") (v "ppBase") (trunc (v "dim") g))) := by
  have hhl := halves_le v h; have hrs := relStride_eq v h
  have hfit0 := rel_fit v h j hj; have hpp := rel_after_pp v h j
  have p1 := Nat.two_pow_pos (kL v); have p2 := Nat.two_pow_pos (kH v)
  have hkL : kL v + 1 ≤ 2 ^ kL v := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hkH : kH v + 1 ≤ 2 ^ kH v := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hkw : kL v ≤ v "w1" := Nat.div_le_self _ _
  have hap := h.addr_pp
  have hsep : valRL v j "addrBase" + valRL v j "k" ≤ valRL v j "ppBase" := by
    change v "addrBase" + kL v ≤ v "ppBase"; omega
  have hcb : valRL v j "ppBase" + 2 ^ valRL v j "k" ≤ valRL v j "cb" := by
    change v "ppBase" + 2 ^ kL v ≤ relBase v j; omega
  have hfit : HoareProductReleaseConsume.endRecord (valRL v j) ≤ valRL v j "dim" := by
    change relBase v j + (2 ^ kL v - kL v - 1) ≤ v "dim"; omega
  have hcan (f : Nat → Bool) :
      HoareProductSuperpositionConsume.canonical (valRL v j) "cb" (trunc (v "dim") f) =
        HoareProductSuperpositionConsume.canonical (valRL v j) "cb" f := by
    unfold HoareProductSuperpositionConsume.canonical
    congr 1
    · refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
      change i < relBase v j at hi
      exact trunc_lt (dim := v "dim") (q := i) f (by omega)
    · refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
      change i < kL v at hi
      exact trunc_lt (dim := v "dim") (q := v "addrBase" + i) f (by omega)
  have hT : ∀ f, RelAdmL v j f → RelAdmL v j (trunc (v "dim") f) := by
    intro f hf
    refine ⟨fun s hs ↦ ?_, fun q h1 h2 ↦ ?_⟩
    · rw [trunc_lt (dim := v "dim") (q := v "ppBase" + s) f (by omega), hcan f]
      exact hf.1 s hs
    · rw [trunc_lt (dim := v "dim") (q := q) f (by omega)]
      exact hf.2 q h1 h2
  exact rows_of_reading (HoareTailRow.relLow v j)
    (HoareAddNoCarryCoherent.recs (relBase v j) (2 ^ kL v - kL v - 1)) B (RelAdmL v j)
    (fun _ ↦ 1) (LookupPP.relAct (kL v) (v "addrBase") (v "ppBase"))
    (fun b Fm hF ↦ by
      simp only [mul_one]
      apply Loop1ProductRows.records_marginal (valRL v j) hfit
      exact HoareProductSpectatorAction.release_on_action F (ctxRL c v j) (valRL v j)
        (ctxRL_values c v j hv) hsep hcb hfit (HoareTailRow.relLow v j)
        (HoarePowerProductRelease.block F (ctxRL c v j) (valRL v j) (ctxRL_values c v j hv))
        Finset.univ b Fm (fun z _ s hs ↦ (hF z).1 s hs) (fun z _ q h1 h2 ↦ (hF z).2 q h1 h2))
    hT (fun _ ↦ rfl)

/-- the high half release's stage rows, from the `powerProductRelease` row -/
theorem relH_rows (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (j : Nat) (hj : j < v "W1") (B : List Nat) :
    ∀ f g, RelAdmH v j f → RelAdmH v j g →
      forgetRest (v "dim") (HoareAddNoCarryCoherent.recs (relBase v j + 2 ^ kL v - kL v - 1)
            (2 ^ kH v - kH v - 1) ++ B)
          (c_eval (HoareTailRow.relHigh v j) (outerOf (v "dim") f g)) =
        forgetRest (v "dim") (HoareAddNoCarryCoherent.recs (relBase v j + 2 ^ kL v - kL v - 1)
            (2 ^ kH v - kH v - 1) ++ B)
          (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
            outerOf (v "dim")
              (LookupPP.relAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v)
                (trunc (v "dim") f))
              (LookupPP.relAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v)
                (trunc (v "dim") g))) := by
  have hhl := halves_le v h; have hrs := relStride_eq v h
  have hfit0 := rel_fit v h j hj; have hpp := rel_after_pp v h j
  have p1 := Nat.two_pow_pos (kL v); have p2 := Nat.two_pow_pos (kH v)
  have hkL : kL v + 1 ≤ 2 ^ kL v := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hkH : kH v + 1 ≤ 2 ^ kH v := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hs : kL v + kH v = v "w1" := by unfold kL kH; omega
  have hap := h.addr_pp
  have hsep : valRH v j "addrBase" + valRH v j "k" ≤ valRH v j "ppBase" := by
    change v "addrBase" + kL v + kH v ≤ v "ppBase" + 2 ^ kL v; omega
  have hcb : valRH v j "ppBase" + 2 ^ valRH v j "k" ≤ valRH v j "cb" := by
    change v "ppBase" + 2 ^ kL v + 2 ^ kH v ≤ relBase v j + 2 ^ kL v - kL v - 1; omega
  have hfit : HoareProductReleaseConsume.endRecord (valRH v j) ≤ valRH v j "dim" := by
    change relBase v j + 2 ^ kL v - kL v - 1 + (2 ^ kH v - kH v - 1) ≤ v "dim"; omega
  have hcan (f : Nat → Bool) :
      HoareProductSuperpositionConsume.canonical (valRH v j) "cb" (trunc (v "dim") f) =
        HoareProductSuperpositionConsume.canonical (valRH v j) "cb" f := by
    unfold HoareProductSuperpositionConsume.canonical
    congr 1
    · refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
      change i < relBase v j + 2 ^ kL v - kL v - 1 at hi
      exact trunc_lt (dim := v "dim") (q := i) f (by omega)
    · refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
      change i < kH v at hi
      exact trunc_lt (dim := v "dim") (q := v "addrBase" + kL v + i) f (by omega)
  have hT : ∀ f, RelAdmH v j f → RelAdmH v j (trunc (v "dim") f) := by
    intro f hf
    refine ⟨fun s hs ↦ ?_, fun q h1 h2 ↦ ?_⟩
    · rw [trunc_lt (dim := v "dim") (q := v "ppBase" + 2 ^ kL v + s) f (by omega), hcan f]
      exact hf.1 s hs
    · rw [trunc_lt (dim := v "dim") (q := q) f (by omega)]
      exact hf.2 q h1 h2
  exact rows_of_reading (HoareTailRow.relHigh v j)
    (HoareAddNoCarryCoherent.recs (relBase v j + 2 ^ kL v - kL v - 1) (2 ^ kH v - kH v - 1)) B
    (RelAdmH v j) (fun _ ↦ 1) (LookupPP.relAct (kH v) (v "addrBase" + kL v)
      (v "ppBase" + 2 ^ kL v))
    (fun b Fm hF ↦ by
      simp only [mul_one]
      apply Loop1ProductRows.records_marginal (valRH v j) hfit
      exact HoareProductSpectatorAction.release_on_action F (ctxRH c v j) (valRH v j)
        (ctxRH_values c v j hv) hsep hcb hfit (HoareTailRow.relHigh v j)
        (HoarePowerProductRelease.block F (ctxRH c v j) (valRH v j) (ctxRH_values c v j hv))
        Finset.univ b Fm (fun z _ s hs ↦ (hF z).1 s hs) (fun z _ q h1 h2 ↦ (hF z).2 q h1 h2))
    hT (fun _ ↦ rfl)

/-! ### The tail's own cells on clean rails and records -/

open FormalRV.Shor.ProgramAdapters.CircPairRail (proj_outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)

/-- a record-controlled command whose record reads `0` on both labels does nothing -/
theorem meas_skip_zero {dim : Nat} (n : Nat) (hn : n < dim) (T : BaseCom dim)
    (f g : Nat → Bool) (hf : f n = false) (hg : g n = false) :
    c_eval (Com.meas n T Com.cskip) (outerOf dim f g) = outerOf dim f g := by
  rw [c_eval_meas, proj_outerOf dim n hn true f g, proj_outerOf dim n hn false f g,
    c_eval_smul]
  simp [hf, hg]

/-- one readout trip on a clean rail bit and a clean record does nothing -/
theorem mzCell_zero (dim base stride cb k : Nat) (hq : base + stride * k < dim)
    (hr : cb + k < dim) (f g : Nat → Bool) (hfq : f (base + stride * k) = false)
    (hgq : g (base + stride * k) = false) (hfr : f (cb + k) = false)
    (hgr : g (cb + k) = false) :
    c_eval (MzOutcomes.mzCell dim base stride cb k) (outerOf dim f g) = outerOf dim f g := by
  show c_eval (writeCell dim (cb + k) (base + stride * k))
    (c_eval (writeCell dim (base + stride * k) (cb + k)) (outerOf dim f g)) = _
  rw [writeCell_pair_clean dim _ _ hq hr f g hfr hgr, hfq, hgq, ite_eq_left rfl, one_smul,
    show update f (cb + k) false = f from by rw [← hfr]; exact update_self f _,
    show update g (cb + k) false = g from by rw [← hgr]; exact update_self g _]
  have e := meas_skip_zero (cb + k) hr (Com.embedU (BaseUCom.X (base + stride * k))) f g hfr hgr
  exact e

/-- the readout chain on clean rail bits and clean records does nothing -/
theorem mzChain_zero (dim base stride cb N : Nat) (hq : ∀ k, k < N → base + stride * k < dim)
    (hr : cb + N ≤ dim) (f g : Nat → Bool)
    (hf : ∀ k, k < N → f (base + stride * k) = false ∧ f (cb + k) = false)
    (hg : ∀ k, k < N → g (base + stride * k) = false ∧ g (cb + k) = false) :
    ∀ n, n ≤ N → c_eval (MzOutcomes.mzChain dim base stride cb n) (outerOf dim f g) =
      outerOf dim f g
  | 0, _ => by simp [MzOutcomes.mzChain, FormalRV.QParam.ExE.comAsc]
  | n + 1, hn => by
    show c_eval (MzOutcomes.mzCell dim base stride cb n)
      (c_eval (MzOutcomes.mzChain dim base stride cb n) (outerOf dim f g)) = _
    rw [mzChain_zero dim base stride cb N hq hr f g hf hg n (by omega)]
    exact mzCell_zero dim base stride cb n (hq n (by omega)) (by omega) f g
      (hf n (by omega)).1 (hg n (by omega)).1 (hf n (by omega)).2 (hg n (by omega)).2

/-- window `j`'s phaseup grid on clean readout records does nothing -/
theorem phaseCom_zero (v : String → Nat) (tb : Nat → Nat) (j : Nat)
    (hpp : v "ppBase" + 2 ^ (v "w1" / 2) + 2 ^ (v "w1" - v "w1" / 2) ≤ mzBase v)
    (hfit : mzBase v + v "D" ≤ v "dim") (f g : Nat → Bool)
    (hf : ∀ b, b < v "D" → f (mzBase v + b) = false)
    (hg : ∀ b, b < v "D" → g (mzBase v + b) = false) :
    c_eval (HoareTailRow.phaseCom v tb j) (outerOf (v "dim") f g) = outerOf (v "dim") f g :=
  FormalRV.Shor.ProgramAdapters.ParityGridPair.mpp_pair_clean _ _ _ _ _ _ _ _ le_rfl hpp hfit f g hf hg

#verify_clean mzChain_zero
#verify_clean phaseCom_zero

end FormalRV.Audit.Gidney2025.TailFramed
