import FormalRV.Audit.Gidney2025.Semantic.Composition.Tail.TailFramedActs
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Coherent.HoareLoop1CohPair
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAfter

/-!
# Run of the framed `tailAfterPrimes` on its family

This module proves `tail_run`, the framed `tailAfterPrimes` run on its family. The first loop moves the
family by the parsed `gLoop1` row, its binder `i` at `P` (`loop_pairs`, `loop_stage`); the readout chain
reads clean rails into clean records (`mz_stage`); and every window returns the family's labels while its
releases' records are forgotten (`window_step`, `windows_run`). The tail's label after `n` first-loop
windows is `tl`, over the index set `TS` of spectator and exponent words.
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
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gL1Req)
open HoareTailRow (Layout relBase mzBase relStride kL kH tailWidth halves_le relStride_eq
  calleeValues loopValues)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1Coherent (trunc trunc_lt copyAct width_le slice_bound)
open HoareLoop3Coherent (BrInv)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto)
open HoareDlogTables (Tables)

/-! ### The tail's family -/

/-- the spectator word with the tail's own readout and release records cleared -/
def spT (v : String → Nat) (z : Nat) (q : Nat) : Bool :=
  if mzBase v ≤ q ∧ q < v "cb" + tailWidth v then false else z.testBit q

/-- the dlog word the tail is handed, `dlogAfter(P, y)` -/
def dA (TT : Tables) (v : String → Nat) (y : Nat) : Nat :=
  HoareDlogTelescoping.weightedWindows (v "W1") (v "w1") y
    (HoareDlogValues.dPrevN TT (v "P") (v "W1") (v "w1") (v "P")) % 2 ^ v "D"

/-- the tail's label after `n` first-loop windows -/
def tl (TT : Tables) (v : String → Nat) (tanf : Nat → Nat) (n : Nat) (x : Nat × Nat) : Nat → Bool :=
  HoareLoop1Coherent.lab (calleeValues v) tanf (spT v x.1) (dA TT v x.2) x.2 n

/-- the family's index set: spectator words and exponent words -/
def TS (v : String → Nat) : Finset (Nat × Nat) :=
  (Finset.range (2 ^ v "dim")) ×ˢ (Finset.range (2 ^ v "m"))

theorem mem_TS (v : String → Nat) (x : Nat × Nat) :
    x ∈ TS v ↔ x.1 < 2 ^ v "dim" ∧ x.2 < 2 ^ v "m" := by
  simp only [TS, Finset.mem_product, Finset.mem_range]

/-- the first loop's geometry at its call values -/
theorem geoC (v : String → Nat) (h : Layout v) : HoareLoop1Coherent.Geo (calleeValues v) := by
  have G := geo_of_layout v h
  exact ⟨G.1, G.2, G.3, G.4, G.5, G.6, G.7, G.8, G.9, G.10, G.11⟩

section labels
variable (TT : Tables) (v : String → Nat) (h : Layout v) (tanf : Nat → Nat) (n : Nat) (x : Nat × Nat)
include h

theorem tl_addr (i : Nat) (hi : i < v "w1") : tl TT v tanf n x (v "addrBase" + i) = false :=
  HoareLoop1Coherent.lab_addr (calleeValues v) tanf _ _ _ n (geoC v h) i hi

theorem tl_pp (s : Nat) (hs : s < 2 ^ v "w1") : tl TT v tanf n x (v "ppBase" + s) = false :=
  HoareLoop1Coherent.lab_pp (calleeValues v) tanf _ _ _ n (geoC v h) s hs

/-- the tail's own records are clean -/
theorem tl_own (q : Nat) (hq : mzBase v ≤ q ∧ q < v "cb" + tailWidth v) :
    tl TT v tanf n x q = false := by
  have G := geo_of_layout v h
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
  have := Nat.two_pow_pos (v "w1")
  unfold mzBase at hq
  unfold tl
  rw [HoareLoop1Coherent.lab_out (calleeValues v) tanf _ _ _ n q
    ⟨by change ¬ (v "expBase" ≤ q ∧ q < v "expBase" + v "m"); omega,
      by change ¬ (v "dlogBase" ≤ q ∧ q < v "dlogBase" + 3 * v "D"); omega,
      by change ¬ (v "addrBase" ≤ q ∧ q < v "addrBase" + v "w1"); omega,
      by change ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w1"); omega,
      by change ¬ (v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v); omega⟩]
  unfold spT mzBase
  rw [ite_eq_left hq]

/-- the first loop's records are clean -/
theorem tl_rec (q : Nat) (hq : v "cb" ≤ q ∧ q < v "cb" + v "W1" * recordStride v) :
    tl TT v tanf n x q = false :=
  HoareLoop1Coherent.lab_rec (calleeValues v) tanf _ _ _ n (geoC v h) q hq

theorem tl_rail1 (k : Nat) (hk : k < v "D") :
    tl TT v tanf n x (v "dlogBase" + 1 + 3 * k) =
      (HoareLoop1Coherent.dl (calleeValues v) tanf n (dA TT v x.2) x.2).testBit k := by
  rw [show v "dlogBase" + 1 + 3 * k = v "dlogBase" + 3 * k + 1 by omega]
  exact HoareLoop1Coherent.lab_rail1 (calleeValues v) tanf _ _ _ n (geoC v h) k hk

end labels

/-! ### A stage read on the pairs of a family -/

theorem family_stage {dim : Nat} {ι : Type} (C : BaseCom dim) (R : List Nat) (S : Finset ι)
    (a : ι → ℂ) (L L' : ι → Nat → Bool)
    (hp : ∀ x ∈ S, ∀ y ∈ S, forgetRest dim R (c_eval C (outerOf dim (L x) (L y))) =
      forgetRest dim R (outerOf dim (L' x) (L' y))) :
    forgetRest dim R (c_eval C (superOf dim S a L)) = forgetRest dim R (superOf dim S a L') := by
  unfold superOf
  rw [c_eval_finset_sum, GEWordContract.forgetRest_sum', GEWordContract.forgetRest_sum']
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum, GEWordContract.forgetRest_sum', GEWordContract.forgetRest_sum']
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, forgetRest_smul, forgetRest_smul,
    hp x hx y hy]

/-! ### The first loop, through its parsed row -/

/-- the first loop's call context: `tOff`, its binder `i` at `P`, the tail's own names -/
noncomputable def lctx (c : Ctx) (v : String → Nat) : Ctx :=
  (((c.withVar "tOff" ((v "P" * v "primeStride" : Nat) : ℂ)).withVar "i"
    ((v "P" : Nat) : ℂ)).withVar "y" ((v "y" : Nat) : ℂ)).withVar "x0" ((v "x0" : Nat) : ℂ)

/-- the table law of the tail's first-loop windows -/
def TableLaw (TT : Tables) (v : String → Nat) (tanf : Nat → Nat) : Prop :=
  ∀ j addr, j < v "W1" → addr < 2 ^ v "w1" →
    AnfFold.anfFoldN tanf (v "w1") (v "D") (v "P" * v "primeStride" + j * 2 ^ v "w1")
        addr (2 ^ v "w1") =
      HoareLoop1Lookup.delta TT (v "P") (v "W1") (v "D") (v "w1") (v "P") j addr % 2 ^ v "D"

/-- the records the first loop's row forgets -/
noncomputable def R1 (F : Nat) (c : Ctx) (v : String → Nat) : List Nat :=
  restWires (v "dim") (Ket.wires gDefs (HoareLoop1Contract.fuel F (calleeValues v)) (lctx c v)
    (HoareLoop1Contract.family HoareLoop1Contract.output))

/-- the first loop sees the tail's spectator word with its own records cleared -/
def zc (v : String → Nat) (z : Nat) : Nat := bitWord (spT v z) (v "dim")

theorem spT_eq (v : String → Nat) (h : Layout v) (z : Nat) (hz : z < 2 ^ v "dim") :
    (fun r ↦ (zc v z).testBit r) = spT v z := by
  funext r
  by_cases hr : r < v "dim"
  · exact testBit_bitWord _ _ _ hr
  · have h1 : (zc v z).testBit r = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (bitWord_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))
    have := h.records_fit; have := h.rec_dim
    rw [h1]
    unfold spT
    rw [ite_eq_right (by omega)]
    exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega)))).symm

section loop
variable (F : Nat) (c : Ctx) (v : String → Nat) (TT : Tables) (aenv : ArrEnv) (h : Layout v)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT : TT.At c)
  (htab : TableLaw TT v (arrAt aenv "Tanf"))
include h hv

theorem lctx_values : ∀ s, (lctx c v).lookupVar s = (calleeValues v s : ℂ) :=
  HoareTailRow.calleeValues_lookup c v hv

theorem R1_mem (w : Nat) (hw : w ∈ R1 F c v) : v "cb" ≤ w ∧ w < mzBase v :=
  HoareLoop1Contract.rest_is_record _ (lctx c v) (calleeValues v) (lctx_values c v h hv)
    (geoC v h) w hw

include ht hT htab

/-- the first loop's `requires` at every amplitude table of its call context -/
theorem loop_req (α : ℕ → ℂ) :
    SProp'.holds gDefs (HoareLoop1Contract.fuel F (calleeValues v))
      (HoareLoop1Contract.ampCtx (lctx c v) (calleeValues v) α) gL1Req.requires := by
  let ca : Ctx := { c with amps := ("α", α) :: c.amps }
  have e := HoareTailRow.loop1_requires_of_table F ca v (fun s ↦ hv s) h (arrAt aenv "Tanf")
    TT hT htab (fun k ↦ ht k)
  refine (CtxCongr.holds_congr gDefs [] (fun _ _ ↦ CtxCongr.FreshOff.nil _) _ _
    (CtxCongr.FreshOff.nil _) _ _ ?_).mpr e
  refine ⟨fun s _ ↦ ?_, rfl, rfl, rfl, rfl⟩
  rw [HoareLoop1Contract.ampCtx_values _ _ (lctx_values c v h hv) α s]
  exact (HoareTailRow.calleeValues_lookup ca v (fun s ↦ hv s) s).symm

omit hv ht hT htab in
theorem lab_zc (n : Nat) (x : Nat × Nat) (hz : x.1 < 2 ^ v "dim") :
    HoareLoop1Coherent.lab (calleeValues v) (arrAt aenv "Tanf")
        (fun r ↦ (zc v x.1, x.2, dA TT v x.2).1.testBit r) (zc v x.1, x.2, dA TT v x.2).2.2
        (zc v x.1, x.2, dA TT v x.2).2.1 n = tl TT v (arrAt aenv "Tanf") n x := by
  show HoareLoop1Coherent.lab _ _ (fun r ↦ (zc v x.1).testBit r) (dA TT v x.2) x.2 n = _
  rw [spT_eq v h x.1 hz]
  rfl

/-- the first loop on a pair of the tail's family, from the parsed `gLoop1` row -/
theorem loop_pairs (x x' : Nat × Nat) (hx : x ∈ TS v) (hx' : x' ∈ TS v) :
    forgetRest (v "dim") (R1 F c v) (c_eval (HoareLoop1Lowering.command (loopValues v) aenv)
        (outerOf (v "dim") (tl TT v (arrAt aenv "Tanf") 0 x) (tl TT v (arrAt aenv "Tanf") 0 x'))) =
      forgetRest (v "dim") (R1 F c v) (outerOf (v "dim") (tl TT v (arrAt aenv "Tanf") (v "W1") x)
        (tl TT v (arrAt aenv "Tanf") (v "W1") x')) := by
  have hz := (mem_TS v x).mp hx; have hz' := (mem_TS v x').mp hx'
  have hmem (y : Nat × Nat) (hy : y.1 < 2 ^ v "dim" ∧ y.2 < 2 ^ v "m") :
      (zc v y.1, y.2, dA TT v y.2) ∈ HoareLoop1Contract.indices (calleeValues v) :=
    (HoareLoop1Contract.mem_indices _ _).mpr
      ⟨bitWord_lt _ _, hy.2, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have e := HoareLoop1Coherent.l1_pair F (lctx c v) (calleeValues v) aenv
    (lctx_values c v h hv) (fun n ↦ ht n) (loop_req F c v TT aenv h hv ht hT htab) TT hT
    (zc v x.1, x.2, dA TT v x.2) (zc v x'.1, x'.2, dA TT v x'.2) (hmem x hz) (hmem x' hz')
  rw [lab_zc v TT aenv h 0 x hz.1, lab_zc v TT aenv h 0 x' hz'.1, lab_zc v TT aenv h _ x hz.1,
    lab_zc v TT aenv h _ x' hz'.1] at e
  exact e

/-- the first loop on the tail's family -/
theorem loop_stage (a : Nat × Nat → ℂ) :
    forgetRest (v "dim") (R1 F c v) (c_eval (HoareLoop1Lowering.command (loopValues v) aenv)
        (superOf (v "dim") (TS v) a (tl TT v (arrAt aenv "Tanf") 0))) =
      forgetRest (v "dim") (R1 F c v)
        (superOf (v "dim") (TS v) a (tl TT v (arrAt aenv "Tanf") (v "W1"))) :=
  family_stage _ _ _ a _ _ (fun x hx x' hx' ↦ loop_pairs F c v TT aenv h hv ht hT htab x x' hx hx')

end loop

/-! ### The records the windows' releases forget -/

def recsL (v : String → Nat) (j : Nat) : List Nat :=
  HoareAddNoCarryCoherent.recs (relBase v j) (2 ^ kL v - kL v - 1)

def recsH (v : String → Nat) (j : Nat) : List Nat :=
  HoareAddNoCarryCoherent.recs (relBase v j + 2 ^ kL v - kL v - 1) (2 ^ kH v - kH v - 1)

/-- the forgotten records after `n` windows, on top of `R` -/
def TB (R : List Nat) (v : String → Nat) : Nat → List Nat
  | 0 => R
  | n + 1 => recsH v n ++ (recsL v n ++ TB R v n)

theorem relBase_succ (v : String → Nat) (j : Nat) :
    relBase v (j + 1) = relBase v j + relStride v := by
  unfold relBase; rw [Nat.succ_mul]; omega

theorem relBase_mono (v : String → Nat) {i j : Nat} (hij : i ≤ j) : relBase v i ≤ relBase v j := by
  unfold relBase
  have := Nat.mul_le_mul_right (relStride v) hij
  omega

theorem relBase_top (v : String → Nat) : relBase v (v "W1") = v "cb" + tailWidth v := by
  unfold relBase mzBase tailWidth; omega

theorem relBase_zero (v : String → Nat) : relBase v 0 = mzBase v + v "D" := by
  unfold relBase; omega

section records
variable (v : String → Nat) (h : Layout v)
include h

theorem mz_fit : mzBase v + v "D" ≤ v "cb" + tailWidth v ∧ v "cb" + tailWidth v ≤ v "dim" := by
  have := h.records_fit; have := h.rec_dim
  unfold mzBase tailWidth at *
  omega

theorem mem_recsL (j q : Nat) :
    q ∈ recsL v j ↔ relBase v j ≤ q ∧ q < relBase v j + (2 ^ kL v - kL v - 1) := by
  unfold recsL
  rw [HoareAddNoCarryCoherent.mem_recs]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨q - relBase v j, by omega, by omega⟩

theorem mem_recsH (j q : Nat) :
    q ∈ recsH v j ↔ relBase v j + (2 ^ kL v - kL v - 1) ≤ q ∧
      q < relBase v j + (2 ^ kL v - kL v - 1) + (2 ^ kH v - kH v - 1) := by
  have hkL : kL v + 1 ≤ 2 ^ kL v := Nat.succ_le_of_lt Nat.lt_two_pow_self
  unfold recsH
  rw [HoareAddNoCarryCoherent.mem_recs]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨q - (relBase v j + 2 ^ kL v - kL v - 1), by omega, by omega⟩

/-- the forgotten records: the first loop's, then the release records of the windows done -/
theorem TB_facts (R : List Nat) (hR : ∀ w ∈ R, v "cb" ≤ w ∧ w < mzBase v) :
    ∀ n, n ≤ v "W1" → ∀ w ∈ TB R v n, v "cb" ≤ w ∧ w < v "dim" ∧
      (w < mzBase v ∨ (relBase v 0 ≤ w ∧ w < relBase v n)) := by
  have hrf := h.records_fit; have hrd := h.rec_dim
  have hrs := relStride_eq v h
  have hmz : mzBase v ≤ v "cb" + tailWidth v := by unfold mzBase tailWidth; omega
  have htop := relBase_top v; have hz := relBase_zero v
  intro n
  induction n with
  | zero =>
    intro _ w hw
    obtain ⟨h1, h2⟩ := hR w hw
    exact ⟨h1, by omega, Or.inl h2⟩
  | succ n ih =>
    intro hn w hw
    have hsn := relBase_succ v n
    have hm0 := relBase_mono v (Nat.zero_le n)
    have hmn := relBase_mono v hn
    have hmz' : mzBase v ≥ v "cb" := by unfold mzBase; omega
    rcases List.mem_append.mp hw with hw | hw
    · have := (mem_recsH v h n w).mp hw
      exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
    rcases List.mem_append.mp hw with hw | hw
    · have := (mem_recsL v h n w).mp hw
      exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
    · obtain ⟨h1, h2, h3⟩ := ih (by omega) w hw
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨h3.1, by omega⟩

end records

theorem nil_lt (dim : Nat) : ∀ w ∈ ([] : List Nat), w < dim :=
  fun _ hw ↦ absurd hw List.not_mem_nil

theorem nil_le (cb : Nat) : ∀ w ∈ ([] : List Nat), cb ≤ w :=
  fun _ hw ↦ absurd hw List.not_mem_nil

theorem nil_ne (B : List Nat) : ∀ w ∈ B, ∀ q ∈ ([] : List Nat), q ≠ w :=
  fun _ _ _ hq ↦ absurd hq List.not_mem_nil

/-! ### Each window stage admits the window's labels -/

section adm
variable (v : String → Nat) (j : Nat) (h : Layout v) (hj : j < v "W1") (f : Nat → Bool)
  (ha : ∀ i < v "w1", f (v "addrBase" + i) = false)
  (hp : ∀ s < 2 ^ v "w1", f (v "ppBase" + s) = false)
  (ho : ∀ q, mzBase v ≤ q → q < v "cb" + tailWidth v → f q = false)
include h hj ha hp

theorem adm_ppL : PpCleanL v (wA v j f) := by
  have q0 := Nat.two_pow_pos (kL v); have q1 := Nat.two_pow_pos (kH v)
  have q2 := Nat.two_pow_pos (v "w1")
  have := halves_le v h
  intro s hs
  rw [wA_pp v j h hj f ha hp s (by omega), hp s (by omega)]

theorem adm_ppH : PpCleanH v (wP1 v j f) := by
  have q0 := Nat.two_pow_pos (kL v); have q1 := Nat.two_pow_pos (kH v)
  have q2 := Nat.two_pow_pos (v "w1")
  have := halves_le v h; have := h.pp_dim
  have := Nat.two_pow_pos (kL v)
  intro s hs
  rw [wP1_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega),
    show v "ppBase" + 2 ^ kL v + s = v "ppBase" + (2 ^ kL v + s) by omega,
    wA_pp v j h hj f ha hp _ (by omega), hp _ (by omega)]

/-- off the address register and the workspace, the window's labels are the label -/
theorem wP2_far (q : Nat) (hq : q < v "dim") (hf : v "ppBase" + 2 ^ v "w1" ≤ q) :
    wP2 v j f q = f q := by
  have q0 := Nat.two_pow_pos (kL v); have q1 := Nat.two_pow_pos (kH v)
  have q2 := Nat.two_pow_pos (v "w1")
  have := halves_le v h; have := h.addr_pp; have := width_le v j
  rw [wP2_eq v j h hj f ha hp q hq, ite_eq_right (by omega), wP1_eq v j h hj f ha hp q hq,
    ite_eq_right (by omega), wA_off v j h hj f ha hp q hq (by omega)]

theorem wR1_far (q : Nat) (hq : q < v "dim") (hf : v "ppBase" + 2 ^ v "w1" ≤ q) :
    wR1 v j f q = f q := by
  have q0 := Nat.two_pow_pos (kL v); have q1 := Nat.two_pow_pos (kH v)
  have q2 := Nat.two_pow_pos (v "w1")
  have := halves_le v h
  rw [wR1_eq v j h hj f ha hp q hq, ite_eq_right (by omega), wP2_far v j h hj f ha hp q hq hf]

include ho

theorem adm_phase : ∀ b < v "D", wP2 v j f (mzBase v + b) = false := by
  have q0 := Nat.two_pow_pos (kL v); have q1 := Nat.two_pow_pos (kH v)
  have q2 := Nat.two_pow_pos (v "w1")
  have hrf := h.records_fit; have hrd := h.rec_dim
  have := h.pp_top; have := h.top_cb
  have hmz : mzBase v + v "D" ≤ v "cb" + tailWidth v := by unfold mzBase tailWidth; omega
  have hmc : v "cb" ≤ mzBase v := by unfold mzBase; omega
  intro b hb
  rw [wP2_far v j h hj f ha hp _ (by omega) (by omega), ho _ (by omega) (by omega)]

theorem adm_relL : RelAdmL v j (wP2 v j f) := by
  have q0 := Nat.two_pow_pos (kL v); have q1 := Nat.two_pow_pos (kH v)
  have q2 := Nat.two_pow_pos (v "w1")
  have hhl := halves_le v h; have := h.addr_pp; have := h.pp_dim
  have hkw : kL v ≤ v "w1" := Nat.div_le_self _ _
  have p0 := Nat.two_pow_pos (kL v); have p1 := Nat.two_pow_pos (kH v)
  have hrs := relStride_eq v h; have hfit := rel_fit v h j hj; have hpp := rel_after_pp v h j
  have hmz : relBase v (j + 1) ≤ relBase v (v "W1") := relBase_mono v hj
  have htop := relBase_top v
  have hz := relBase_zero v; have hm0 := relBase_mono v (Nat.zero_le j)
  refine ⟨fun s hs ↦ ?_, fun q h1 h2 ↦ ?_⟩
  · show wP2 v j f (v "ppBase" + s) =
      ppUpto (bitWord (fun i ↦ wP2 v j f (v "addrBase" + i)) (kL v)) s (kL v)
    rw [wP2_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega),
      wP1_eq v j h hj f ha hp _ (by omega), ite_eq_left ⟨by omega, by omega⟩,
      Nat.add_sub_cancel_left]
    congr 1
    unfold addrWord
    refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
    rw [trunc_lt _ (by omega), wP2_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega),
      wP1_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega)]
  · have hs := relBase_succ v j
    rw [wP2_far v j h hj f ha hp q (by omega) (by omega)]
    exact ho q (by omega) (by omega)

theorem adm_relH : RelAdmH v j (wR1 v j f) := by
  have q0 := Nat.two_pow_pos (kL v); have q1 := Nat.two_pow_pos (kH v)
  have q2 := Nat.two_pow_pos (v "w1")
  have hhl := halves_le v h; have := h.addr_pp; have := h.pp_dim
  have hsum : kL v + kH v = v "w1" := by unfold kL kH; omega
  have p0 := Nat.two_pow_pos (kL v); have p1 := Nat.two_pow_pos (kH v)
  have hkL : kL v + 1 ≤ 2 ^ kL v := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hrs := relStride_eq v h; have hfit := rel_fit v h j hj; have hpp := rel_after_pp v h j
  have hmz : relBase v (j + 1) ≤ relBase v (v "W1") := relBase_mono v hj
  have htop := relBase_top v
  have hz := relBase_zero v; have hm0 := relBase_mono v (Nat.zero_le j)
  refine ⟨fun s hs ↦ ?_, fun q h1 h2 ↦ ?_⟩
  · show wR1 v j f (v "ppBase" + 2 ^ kL v + s) =
      ppUpto (bitWord (fun i ↦ wR1 v j f (v "addrBase" + kL v + i)) (kH v)) s (kH v)
    rw [wR1_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega),
      wP2_eq v j h hj f ha hp _ (by omega), ite_eq_left ⟨by omega, by omega⟩,
      Nat.add_sub_cancel_left]
    congr 1
    unfold addrWord
    refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
    rw [trunc_lt _ (by omega), wR1_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega),
      wP2_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega)]
  · have hs := relBase_succ v j
    rw [wR1_far v j h hj f ha hp q (by omega) (by omega)]
    exact ho q (by omega) (by omega)

end adm

/-! ### The readout chain and the windows, on the branch invariant -/

open HoareLoop1Coherent (stage_frames brInv_start keyBranch_nil framesIn_of_frames)

section run
variable (c : Ctx) (v : String → Nat) (h : Layout v)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (tb : Nat → Nat) (a : Nat × Nat → ℂ)
  (T : Nat × Nat → Nat → Bool)
  (hTa : ∀ x ∈ TS v, ∀ i < v "w1", T x (v "addrBase" + i) = false)
  (hTp : ∀ x ∈ TS v, ∀ s < 2 ^ v "w1", T x (v "ppBase" + s) = false)
  (hTo : ∀ x ∈ TS v, ∀ q, mzBase v ≤ q → q < v "cb" + tailWidth v → T x q = false)
  (R : List Nat) (hR : ∀ w ∈ R, v "cb" ≤ w ∧ w < mzBase v)
include h hTo hR

/-- the readout chain reads the clean rail into clean records: the family is unchanged -/
theorem mz_stage (hdl : ∀ x ∈ TS v, ∀ k < v "D", T x (v "dlogBase" + 1 + 3 * k) = false)
    (ρ : DensityMat (v "dim")) (I : BrInv [] R (TS v) (fun _ ↦ a) (fun _ ↦ T) ρ) :
    BrInv [] R (TS v) (fun _ ↦ a) (fun _ ↦ T)
      (c_eval (MzOutcomes.mzChain (v "dim") (v "dlogBase" + 1) 3 (mzBase v) (v "D")) ρ) := by
  have hrf := h.records_fit; have hrd := h.rec_dim; have := h.dlog_addr; have := h.addr_pp
  have := h.pp_dim; have := h.pp_top; have := h.top_cb
  have q2 := Nat.two_pow_pos (v "w1")
  have hmz : mzBase v + v "D" ≤ v "cb" + tailWidth v := by unfold mzBase tailWidth; omega
  have hmc : v "cb" ≤ mzBase v := by unfold mzBase; omega
  have hRd : ∀ w ∈ R, w < v "dim" := fun w hw ↦ by have := hR w hw; omega
  have I1 := HoareLoop3Coherent.stage_plain [] R [] (nil_lt _) hRd (nil_lt _) (nil_ne _)
    (nil_ne _) (TS v) _ _ ρ I
    (fun f ↦ ∀ k < v "D", f (v "dlogBase" + 1 + 3 * k) = false ∧ f (mzBase v + k) = false)
    (fun f f' hag hf k hk ↦ by
      rw [← hag _ (by omega) (fun hm ↦ by have := hR _ hm; omega),
        ← hag (mzBase v + k) (by omega) (fun hm ↦ by have := hR _ hm; omega)]
      exact hf k hk)
    (fun m _ x hx k hk ↦ ⟨hdl x hx k hk, hTo x hx _ (by omega) (by omega)⟩)
    (MzOutcomes.mzChain (v "dim") (v "dlogBase" + 1) 3 (mzBase v) (v "D")) (fun _ ↦ 1)
    (fun f ↦ f) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ hag w hw hwB ↦ hag w hw hwB) (fun _ _ _ _ _ ↦ rfl)
    (fun f g hf hg ↦ by
      rw [mzChain_zero (v "dim") (v "dlogBase" + 1) 3 (mzBase v) (v "D")
        (fun k hk ↦ by omega) (by omega) f g hf hg (v "D") le_rfl]
      simp only [star_one, mul_one, one_smul])
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 (nil_lt _) (fun _ _ _ _ ↦ mul_one _) (fun _ _ _ _ _ _ ↦ rfl)

include hv hTa hTp

/-- one window returns the family's labels, its releases' records forgotten -/
theorem window_step (F : Nat) (j : Nat) (hj : j < v "W1") (ρ : DensityMat (v "dim"))
    (I : BrInv [] (TB R v j) (TS v) (fun _ ↦ a) (fun _ ↦ T) ρ) :
    BrInv [] (TB R v (j + 1)) (TS v) (fun _ ↦ a) (fun _ ↦ T)
      (c_eval (HoareTailRow.windowCom v tb j) ρ) := by
  have G := geo_of_layout v h
  have hhl := halves_le v h; have := h.addr_pp; have := h.pp_dim; have := h.pp_top
  have := h.top_cb; have := h.half_pos; have := h.half_pos'
  have q0 := Nat.two_pow_pos (kL v); have q1 := Nat.two_pow_pos (kH v)
  have q2 := Nat.two_pow_pos (v "w1")
  have hkw : kL v ≤ v "w1" := Nat.div_le_self _ _
  have hsum : kL v + kH v = v "w1" := by unfold kL kH; omega
  have hB := TB_facts v h R hR j (Nat.le_of_lt hj)
  have hfit := rel_fit v h j hj; have hrs := relStride_eq v h
  have hpp := rel_after_pp v h j; have hs := relBase_succ v j
  have hkL : kL v + 1 ≤ 2 ^ kL v := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hkH : kH v + 1 ≤ 2 ^ kH v := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hmc : v "cb" ≤ mzBase v := by unfold mzBase; omega
  obtain ⟨hmz1, hmz2⟩ := mz_fit v h
  have hz0 := relBase_zero v
  have hm0 : relBase v 0 ≤ relBase v j := relBase_mono v (Nat.zero_le j)
  have hBc : ∀ w ∈ TB R v j, v "cb" ≤ w := fun w hw ↦ (hB w hw).1
  have hBd : ∀ w ∈ TB R v j, w < v "dim" := fun w hw ↦ (hB w hw).2.1
  have low (q : Nat) (hq : q < v "cb") : q ∉ TB R v j := fun hm ↦ by have := hBc q hm; omega
  -- the copy
  have I1 := stage_frames [] (TB R v j) [] (nil_lt _) hBd (nil_lt _) (nil_ne _) (nil_ne _)
    (nil_le (v "cb")) hBc (TS v) (fun _ ↦ a) (fun _ ↦ T) ρ I (fun _ ↦ True)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (HoareLoop1Lowering.copyCommand v j)
    (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) (copyAct v j) (HoareLoop1Coherent.copy_frames v G j hj)
    (HoareLoop1Coherent.copy_rows v G j hj F c _)
  -- the low half's power product
  have I2 := stage_frames [] (TB R v j) [] (nil_lt _) hBd (nil_lt _) (nil_ne _) (nil_ne _)
    (nil_le (v "cb")) hBc (TS v) _ _ _ I1 (PpCleanL v)
    (fun f f' hag hf s hs ↦ by
      rw [← hag _ (by omega) (low _ (by omega))]; exact hf s hs)
    (fun m _ x hx ↦ adm_ppL v j h hj (T x) (hTa x hx) (hTp x hx))
    (HoareTailRow.ppLow v) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl)
    (LookupPP.ppAct (kL v) (v "addrBase") (v "ppBase"))
    ((framesIn_of_frames (LookupPP.Frames_ppAct (kL v) (v "addrBase") (v "ppBase")
      h.half_pos (by omega))).mono (fun _ hs ↦ by omega))
    (ppL_rows F c v h hv _)
  -- the high half's power product
  have I3 := stage_frames [] (TB R v j) [] (nil_lt _) hBd (nil_lt _) (nil_ne _) (nil_ne _)
    (nil_le (v "cb")) hBc (TS v) _ _ _ I2 (PpCleanH v)
    (fun f f' hag hf s hs ↦ by
      rw [← hag _ (by omega) (low _ (by omega))]; exact hf s hs)
    (fun m _ x hx ↦ adm_ppH v j h hj (T x) (hTa x hx) (hTp x hx))
    (HoareTailRow.ppHigh v) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl)
    (LookupPP.ppAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v))
    ((framesIn_of_frames (LookupPP.Frames_ppAct (kH v) (v "addrBase" + kL v)
      (v "ppBase" + 2 ^ kL v) h.half_pos' (by omega))).mono (fun _ hs ↦ by omega))
    (ppH_rows F c v h hv _)
  -- the record-controlled phases, on clean readout records
  have I4 := HoareLoop3Coherent.stage_plain [] (TB R v j) [] (nil_lt _) hBd (nil_lt _)
    (nil_ne _) (nil_ne _) (TS v) _ _ _ I3 (fun f ↦ ∀ b < v "D", f (mzBase v + b) = false)
    (fun f f' hag hf b hb ↦ by
      rw [← hag _ (by omega) (fun hm ↦ by rcases (hB _ hm).2.2 with h' | h' <;> omega)]
      exact hf b hb)
    (fun m _ x hx ↦ adm_phase v j h hj (T x) (hTa x hx) (hTp x hx) (hTo x hx))
    (HoareTailRow.phaseCom v tb j) (fun _ ↦ 1) (fun f ↦ f) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ hag w hw hwB ↦ hag w hw hwB) (fun _ _ _ _ _ ↦ rfl)
    (fun f g hf hg ↦ by
      rw [phaseCom_zero v tb j (by
          have := hhl; unfold kL kH at this; unfold mzBase; omega) (by omega) f g hf hg]
      simp only [star_one, mul_one, one_smul])
  -- the low half's release
  have I5 := stage_frames [] (TB R v j) (recsL v j) (nil_lt _) hBd
    (fun w hw ↦ by have := (mem_recsL v h j w).mp hw; omega) (nil_ne _) (nil_ne _)
    (nil_le (v "cb")) hBc (TS v) _ _ _ I4 (RelAdmL v j)
    (fun f f' hag hf ↦ by
      refine ⟨fun s hs ↦ ?_, fun q h1 h2 ↦ ?_⟩
      · have hc : (HoareProductSuperpositionConsume.canonical (valRL v j) "cb" f).2 =
            (HoareProductSuperpositionConsume.canonical (valRL v j) "cb" f').2 :=
          bitWord_congr _ _ _ (fun i hi ↦ by
            change i < kL v at hi
            exact hag _ (by change v "addrBase" + i < v "dim"; omega)
              (low _ (by change v "addrBase" + i < v "cb"; omega)))
        rw [← hag _ (by omega) (low _ (by omega)), ← hc]
        exact hf.1 s hs
      · rw [← hag q (by omega) (fun hm ↦ by rcases (hB _ hm).2.2 with h' | h' <;> omega)]
        exact hf.2 q h1 h2)
    (fun m _ x hx ↦ adm_relL v j h hj (T x) (hTa x hx) (hTp x hx) (hTo x hx))
    (HoareTailRow.relLow v j) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl)
    (LookupPP.relAct (kL v) (v "addrBase") (v "ppBase"))
    ((framesIn_of_frames (GidneyEkera2021.SemanticProof.Frames_relAct (kL v) (v "addrBase")
      (v "ppBase") (by omega))).mono (fun _ hs ↦ by omega))
    (relL_rows F c v h hv j hj _)
  -- the high half's release
  have hB6 : ∀ w ∈ recsL v j ++ TB R v j, v "cb" ≤ w ∧ w < v "dim" ∧
      (w < mzBase v ∨ (relBase v 0 ≤ w ∧ w < relBase v j + (2 ^ kL v - kL v - 1))) := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · have := (mem_recsL v h j w).mp hw
      exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
    · obtain ⟨h1, h2, h3⟩ := hB w hw
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨h3.1, by omega⟩
  have I6 := stage_frames [] (recsL v j ++ TB R v j) (recsH v j) (nil_lt _)
    (fun w hw ↦ (hB6 w hw).2.1)
    (fun w hw ↦ by have := (mem_recsH v h j w).mp hw; omega) (nil_ne _) (nil_ne _)
    (nil_le (v "cb")) (fun w hw ↦ (hB6 w hw).1) (TS v) _ _ _ I5 (RelAdmH v j)
    (fun f f' hag hf ↦ by
      have low6 (q : Nat) (hq : q < v "cb") : q ∉ recsL v j ++ TB R v j :=
        fun hm ↦ by have := (hB6 q hm).1; omega
      refine ⟨fun s hs ↦ ?_, fun q h1 h2 ↦ ?_⟩
      · have hc : (HoareProductSuperpositionConsume.canonical (valRH v j) "cb" f).2 =
            (HoareProductSuperpositionConsume.canonical (valRH v j) "cb" f').2 :=
          bitWord_congr _ _ _ (fun i hi ↦ by
            change i < kH v at hi
            exact hag _ (by change v "addrBase" + kL v + i < v "dim"; omega)
              (low6 _ (by change v "addrBase" + kL v + i < v "cb"; omega)))
        rw [← hag _ (by omega) (low6 _ (by omega)), ← hc]
        exact hf.1 s hs
      · rw [← hag q (by omega) (fun hm ↦ by rcases (hB6 _ hm).2.2 with h' | h' <;> omega)]
        exact hf.2 q h1 h2)
    (fun m _ x hx ↦ adm_relH v j h hj (T x) (hTa x hx) (hTp x hx) (hTo x hx))
    (HoareTailRow.relHigh v j) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl)
    (LookupPP.relAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v))
    ((framesIn_of_frames (GidneyEkera2021.SemanticProof.Frames_relAct (kH v)
      (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v) (by omega))).mono (fun _ hs ↦ by omega))
    (relH_rows F c v h hv j hj _)
  -- the uncopy
  have hB7 := TB_facts v h R hR (j + 1) hj
  have I7 := stage_frames [] (TB R v (j + 1)) [] (nil_lt _) (fun w hw ↦ (hB7 w hw).2.1)
    (nil_lt _) (nil_ne _) (nil_ne _) (nil_le (v "cb")) (fun w hw ↦ (hB7 w hw).1) (TS v) _ _ _ I6
    (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (HoareLoop1Lowering.copyCommand v j) (fun _ ↦ 1) (fun _ _ _ _ _ ↦ rfl) (copyAct v j)
    (HoareLoop1Coherent.copy_frames v G j hj) (HoareLoop1Coherent.copy_rows v G j hj F c _)
  have I8 := FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr (amp' := fun _ ↦ a) (lab' := fun _ ↦ T) I7 (nil_lt _)
    (fun _ _ _ _ ↦ by simp only [mul_one])
    (fun _ _ x hx q hq ↦ wU_eq v j h hj (T x) (hTa x hx) (hTp x hx) q hq)
  exact I8

/-- the windows, one after another -/
theorem windows_run (F : Nat) (ρ : DensityMat (v "dim"))
    (I : BrInv [] R (TS v) (fun _ ↦ a) (fun _ ↦ T) ρ) :
    ∀ n, n ≤ v "W1" → BrInv [] (TB R v n) (TS v) (fun _ ↦ a) (fun _ ↦ T)
      (c_eval ((List.range n).foldl
        (fun acc j ↦ Com.useq acc (HoareTailRow.windowCom v tb j)) Com.cskip) ρ) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil, c_eval_skip]
    exact I
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq]
    exact window_step c v h hv tb a T hTa hTp hTo R hR F n hn _ (ih (by omega))

end run

/-! ### The whole tail on its family -/

section whole
variable (F : Nat) (c : Ctx) (v : String → Nat) (TT : Tables) (aenv : ArrEnv) (tb : Nat → Nat) (h : Layout v)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT : TT.At c)
  (htab : TableLaw TT v (arrAt aenv "Tanf"))
include h hv ht hT htab

/-- the first loop clears the dlog rail: `dlogAfter(P+1, y) = 0` -/
theorem dl_zero (F : Nat) (y : Nat) (hy : y < 2 ^ v "m") :
    HoareLoop1Coherent.dl (calleeValues v) (arrAt aenv "Tanf") (v "W1") (dA TT v y) y = 0 := by
  have e := HoareLoop1Contract.dl_eq_accumulator F (lctx c v) (calleeValues v)
    (lctx_values c v h hv)
    (HoareTailRow.loop1_requires_of_table F c v hv h (arrAt aenv "Tanf") TT hT htab ht) aenv
    (fun n ↦ ht n) TT hT y (dA TT v y) hy (Nat.mod_lt _ (Nat.two_pow_pos _)) (v "W1") le_rfl
  rw [e]
  show (dA TT v y + HoareLoop1Value.windowSum TT (v "W1") (v "P") (v "W1") (v "D") (v "w1") (v "P") y)
    % 2 ^ v "D" = 0
  unfold dA
  rw [HoareDlogTelescoping.iteration_telescopes, HoareDlogTelescoping.current_tail, Nat.zero_mod]

/-- the framed tail's run: its family, the loop's and releases' records forgotten -/
theorem tail_run (a : Nat × Nat → ℂ) :
    forgetRest (v "dim") (TB (R1 F c v) v (v "W1"))
        (c_eval (HoareTailRow.command v aenv tb)
          (superOf (v "dim") (TS v) a (tl TT v (arrAt aenv "Tanf") 0))) =
      forgetRest (v "dim") (TB (R1 F c v) v (v "W1"))
        (superOf (v "dim") (TS v) a (tl TT v (arrAt aenv "Tanf") (v "W1"))) := by
  have hR := R1_mem F c v h hv
  have hpos : (superOf (v "dim") (TS v) a (tl TT v (arrAt aenv "Tanf") 0)).PosSemidef := by
    rw [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have I0 := brInv_start (R1 F c v) (TS v) a (tl TT v (arrAt aenv "Tanf") (v "W1")) _
    (c_eval_psd_preserving _ _ hpos) (loop_stage F c v TT aenv h hv ht hT htab a)
  have hTa : ∀ x ∈ TS v, ∀ i < v "w1",
      tl TT v (arrAt aenv "Tanf") (v "W1") x (v "addrBase" + i) = false :=
    fun x _ i hi ↦ tl_addr TT v h _ _ x i hi
  have hTp : ∀ x ∈ TS v, ∀ s < 2 ^ v "w1",
      tl TT v (arrAt aenv "Tanf") (v "W1") x (v "ppBase" + s) = false :=
    fun x _ s hs ↦ tl_pp TT v h _ _ x s hs
  have hTo : ∀ x ∈ TS v, ∀ q, mzBase v ≤ q → q < v "cb" + tailWidth v →
      tl TT v (arrAt aenv "Tanf") (v "W1") x q = false :=
    fun x _ q h1 h2 ↦ tl_own TT v h _ _ x q ⟨h1, h2⟩
  have hdl : ∀ x ∈ TS v, ∀ k < v "D",
      tl TT v (arrAt aenv "Tanf") (v "W1") x (v "dlogBase" + 1 + 3 * k) = false := by
    intro x hx k hk
    rw [tl_rail1 TT v h _ _ x k hk, dl_zero c v TT aenv h hv ht hT htab F x.2 ((mem_TS v x).mp hx).2,
      Nat.zero_testBit]
  have I1 := mz_stage v h a _ hTo _ hR hdl _ I0
  have I2 := windows_run c v h hv tb a _ hTa hTp hTo _ hR F _ I1 (v "W1") le_rfl
  have e := I2.br 0 (by simp)
  rw [keyBranch_nil] at e
  exact e

end whole

#verify_clean loop_pairs
#verify_clean window_step
#verify_clean tail_run

end FormalRV.Audit.Gidney2025.TailFramed
