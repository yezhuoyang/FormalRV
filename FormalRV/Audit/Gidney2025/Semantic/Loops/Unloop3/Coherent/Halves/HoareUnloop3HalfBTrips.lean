import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3HalfATrips
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3HalfBLabels

/-!
# Trips of gUnloop3HalfB through the parsed step row

This module runs the trips of `gUnloop3HalfB`, each through the parsed `gUnloop3Step` row
(`HoareUnloop3StepCells.source_row_closed`) at the trip's context and the trip's saved reading
`bitN ms (W3b-1-k)`: after `k` trips, forgetting the record bands of those trips, the state is the half's
family at the `k`-th accumulator with every member's amplitude multiplied by the product of the trips' row
phases `(-1)^(m_j * wrap_j)` (`tripsB`). `accNB`, `phK` and `phiK` are the accumulator, a trip's phase and the
phase product, and `tripB_blockAt` is the trip's row with its `requires` rebuilt from the half's.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values)
open HoareUnloop3StepCells (Member famIdx swOf Layout bandWidth rowFuel outLabel)
open HoareUnloop3StepLowering (flag)
open HoareUnloop3HalfLowering (trip stepCmd)
open HoareUnloop3HalfCells (StepReq)
open HoareAddNoCarryCoherent (recs mem_recs)
open ReadoutGraphSupport (Meets Supported supported_of_satCells satCells_of_marginal
  meets_invariant marginal_stage evalLin)
open scoped BigOperators ComplexOrder

/-! ### The trip's value maps -/

/-- The trip's lookup value on window `x` and residue `r`. -/
noncomputable def lkB (v : String → Nat) (tanf : Nat → Nat) (k x r : Nat) : Nat :=
  AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (trip v true k "tOff")
    (winR v k r + 2 ^ v "w3" * x) (2 ^ (2 * v "w3"))

/-- The half's accumulator after `k` trips, from `a0`. -/
noncomputable def accNB (v : String → Nat) (tanf : Nat → Nat) (a0 x r : Nat) : Nat → Nat
  | 0 => a0
  | k + 1 => HoareModAddBackChain.result (v "ell") (v "modulus")
      ((accNB v tanf a0 x r k + lkB v tanf k x r) % 2 ^ (v "ell" + 1))

/-- Trip `k`'s row phase. -/
noncomputable def phK (v : String → Nat) (tanf : Nat → Nat) (ms a0 x r k : Nat) : ℂ :=
  (-1 : ℂ) ^ (mB ms v k *
    bitN ((accNB v tanf a0 x r k + lkB v tanf k x r) % 2 ^ (v "ell" + 1)) (v "ell"))

/-- The product of the first `k` trips' phases. -/
noncomputable def phiK (v : String → Nat) (tanf : Nat → Nat) (ms a0 x r : Nat) : Nat → ℂ
  | 0 => 1
  | k + 1 => phiK v tanf ms a0 x r k * phK v tanf ms a0 x r k

theorem phK_unit (v : String → Nat) (tanf : Nat → Nat) (ms a0 x r k : Nat) :
    phK v tanf ms a0 x r k * star (phK v tanf ms a0 x r k) = 1 := by
  unfold phK
  rw [star_pow, star_neg, star_one, ← mul_pow]
  norm_num

theorem accNB_lt (v : String → Nat) (tanf tb : Nat → Nat) (h : HLayB v)
    (hf : ∀ k2 < v "W3b", TripFactsB v tanf tb k2) (a0 x r : Nat) (ha : a0 < v "modulus")
    (hx : x < 2 ^ v "w3") : ∀ k, k ≤ v "W3b" → accNB v tanf a0 x r k < v "modulus"
  | 0, _ => ha
  | k + 1, hk => by
    have ih := accNB_lt v tanf tb h hf a0 x r ha hx k (by omega)
    have htab := (hf k (by omega)).tabB
    have hwin : winR v k r + 2 ^ v "w3" * x < 2 ^ (2 * v "w3") := by
      have h1 : winR v k r < 2 ^ v "w3" := Nat.mod_lt _ (Nat.two_pow_pos _)
      have h2 : 2 ^ (2 * v "w3") = 2 ^ v "w3" * 2 ^ v "w3" := by rw [two_mul, pow_add]
      have h3 : 2 ^ v "w3" * x + 2 ^ v "w3" ≤ 2 ^ v "w3" * 2 ^ v "w3" := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx
      omega
    obtain ⟨hlt, heq⟩ := htab _ hwin
    unfold accNB lkB
    rw [heq, result_tab _ _ _ _ h.mod_le (by have := h.mod2; omega) ih hlt]
    exact Nat.mod_lt _ (by have := h.mod2; omega)

theorem accNB_lt_pow (v : String → Nat) (tanf tb : Nat → Nat) (h : HLayB v)
    (hf : ∀ k2 < v "W3b", TripFactsB v tanf tb k2) (a0 x r : Nat) (ha : a0 < v "modulus")
    (hx : x < 2 ^ v "w3") (k : Nat) (hk : k ≤ v "W3b") :
    accNB v tanf a0 x r k < 2 ^ (v "ell" + 1) := by
  have := accNB_lt v tanf tb h hf a0 x r ha hx k hk
  have := h.mod_le
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ (v "ell"))
  omega

/-! ### The trip's row map on the half's label -/

noncomputable def piKB (v : String → Nat) (aenv : ArrEnv) (ms k : Nat) (u : Nat → Bool) :
    Nat → Bool :=
  outL (trip v true k) aenv (mB ms v k) (canonOf (trip v true k) u)

theorem piKB_hLabB (v : String → Nat) (aenv : ArrEnv) (h : HLayB v) (k : Nat)
    (hk : k < v "W3b") (ms z x r a : Nat) (hx : x < 2 ^ v "w3")
    (hr : r < 2 ^ (v "W3b" * v "w3")) (ha : a < 2 ^ (v "ell" + 1)) :
    piKB v aenv ms k (hLabB v ms z x r a) = hLabB v ms z x r (HoareModAddBackChain.result
      (v "ell") (v "modulus") ((a + lkB v (arrAt aenv "Tanf") k x r) % 2 ^ (v "ell" + 1))) := by
  unfold piKB outL
  rw [canon_hLabB v h k hk ms z x r a hx ha]
  simp only [trB_ell, trB_modulus]
  have hsw : swOf (trip v true k) aenv (bitWord (hLabB v ms z x r a) (v "dim"), x, winR v k r,
      a) = (a + lkB v (arrAt aenv "Tanf") k x r) % 2 ^ (v "ell" + 1) := rfl
  rw [hsw]
  exact outL_hLabB v h k hk ms z x r a _ hx hr

theorem ph_hLabB (v : String → Nat) (aenv : ArrEnv) (h : HLayB v) (k : Nat)
    (hk : k < v "W3b") (ms z x r a : Nat) (hx : x < 2 ^ v "w3")
    (ha : a < 2 ^ (v "ell" + 1)) :
    ph (trip v true k) aenv (mB ms v k) (canonOf (trip v true k) (hLabB v ms z x r a)) =
      (-1 : ℂ) ^ (mB ms v k *
        bitN ((a + lkB v (arrAt aenv "Tanf") k x r) % 2 ^ (v "ell" + 1)) (v "ell")) := by
  rw [canon_hLabB v h k hk ms z x r a hx ha]
  rfl

/-! ### The lowered half, trip by trip -/

noncomputable def tripsCmdB (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (k : Nat) :
    BaseCom (v "dim") :=
  (List.range k).foldl (fun acc j ↦ Com.useq acc (stepCmd v true aenv tb j)) Com.cskip

theorem tripsCmdB_succ (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (k : Nat) :
    tripsCmdB v aenv tb (k + 1) =
      Com.useq (tripsCmdB v aenv tb k) (stepCmd v true aenv tb k) := by
  simp [tripsCmdB, List.range_succ, List.foldl_append]

theorem command_tripsB (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    HoareUnloop3HalfLowering.command v true aenv tb = tripsCmdB v aenv tb (v "W3b") := rfl

def tripCtxB (c : Ctx) (v : String → Nat) (k : Nat) : Ctx :=
  { c with vars := (["j", "k", "tOff", "rOff", "cb"].map
      (fun n ↦ (n, (trip v true k n : ℂ)))) ++ c.vars }

theorem tripCtxB_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (k : Nat) : ∀ s, (tripCtxB c v k).lookupVar s = (trip v true k s : ℂ) := by
  intro s
  by_cases h0 : s = "j"
  · subst s; simp [tripCtxB, Ctx.lookupVar]
  by_cases h1 : s = "k"
  · subst s; simp [tripCtxB, Ctx.lookupVar]
  by_cases h2 : s = "tOff"
  · subst s; simp [tripCtxB, Ctx.lookupVar]
  by_cases h3 : s = "rOff"
  · subst s; simp [tripCtxB, Ctx.lookupVar]
  by_cases h4 : s = "cb"
  · subst s; simp [tripCtxB, Ctx.lookupVar]
  rw [HoareUnloop3HalfLowering.trip_ne v true k s h0 h1 h2 h3 h4]
  simpa [tripCtxB, Ctx.lookupVar, h0, h1, h2, h3, h4, Ne.symm h0, Ne.symm h1, Ne.symm h2,
    Ne.symm h3, Ne.symm h4] using! hv s

theorem tripCtxB_arr (c : Ctx) (v : String → Nat) (k : Nat) (nm : String) (n : Nat) :
    (tripCtxB c v k).lookupArr nm n = c.lookupArr nm n := rfl

/-- The trip's row, from the proved parsed step row, at every amplitude table with the
trip's saved reading: its `requires` rebuilt from the half's. -/
theorem tripB_blockAt (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (k : Nat)
    (hfk : TripFactsB v (arrAt aenv "Tanf") tb k) (m : Nat) (hm : m < 2) (g : Nat → ℂ) :
    BlockAt ResourceProof.gU3SReq gDefs (rowFuel F (trip v true k))
      (rowCtx (tripCtxB c v k) m g) (v "dim") (stepCmd v true aenv tb k) := by
  have hvR := tripCtxB_values c v hv k
  have hB := (sourceRow_none _ _ _ _ _ _ rfl).mp
    (HoareUnloop3StepCells.source_row_closed F (tripCtxB c v k) (trip v true k) aenv tb hvR
      (fun n ↦ by rw [tripCtxB_arr]; exact ht n) (fun n ↦ by rw [tripCtxB_arr]; exact hb n))
  apply blockAt_of_block _ _ _ _ hB m hm g
  have hrf : rowFuel F (Symbolic.Env.update (trip v true k) "m" m) = rowFuel F (trip v true k) := by
    simp [rowFuel, Symbolic.Env.update]
  rw [← hrf]
  exact step_requires_of F _ _ (arrAt aenv "Tanf") tb (rowCtx_values _ _ hvR m g)
    (fun n ↦ by rw [rowCtx_arr, tripCtxB_arr]; exact ht n)
    (fun n ↦ by rw [rowCtx_arr, tripCtxB_arr]; exact hb n) (stepReq_bm hfk.req m)
    (by simpa [Symbolic.Env.update] using! hfk.mod_le)
    (tabNum_congr v _ _ _ (by simp [Symbolic.Env.update]; rfl) (by simp [Symbolic.Env.update]; rfl)
      (by simp [Symbolic.Env.update]; rfl) (by simpa [Symbolic.Env.update] using! hfk.tabB))
    (ventNum_congr v _ _ _ _ (by simp [Symbolic.Env.update]; rfl) (by simp [Symbolic.Env.update]; rfl)
      (by simpa [Symbolic.Env.update] using! hfk.ventB))

theorem canon_offB (v : String → Nat) (h : HLayB v) (k : Nat) (hk : k < v "W3b")
    (u u' : Nat → Bool) (hag : ∀ q, q < v "cb" → u q = u' q) :
    (canonOf (trip v true k) u).2 = (canonOf (trip v true k) u').2 := by
  have hh := h.all
  have hkw := kw_le v k (by omega)
  unfold canonOf winW HoareUnloop3StepCells.accW
  simp only [trB_dlogBase, trB_j, trB_w3, trB_resBase, trB_k, trB_helpBase, trB_ell]
  have e1 : bitWord (fun i ↦ u (v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1 + 3 * i))
      (v "w3") = bitWord (fun i ↦ u' (v "dlogBase" + 3 * ((v "W3a" - 1 - v "u2") * v "w3") + 1 +
        3 * i)) (v "w3") :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ hag _ (by omega))
  have e2 : bitWord (fun i ↦ u (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 + 3 * i))
      (v "w3") = bitWord (fun i ↦ u' (v "resBase" + 3 * ((v "W3b" - 1 - k) * v "w3") + 1 +
        3 * i)) (v "w3") :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ hag _ (by omega))
  have e3 : bitWord (fun i ↦ u (v "helpBase" + (3 * i + 1))) (v "ell" + 1) =
      bitWord (fun i ↦ u' (v "helpBase" + (3 * i + 1))) (v "ell" + 1) :=
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun i hi ↦ hag _ (by omega))
  rw [e1, e2, e3]

/-- The row phase reads only the member's windows and accumulator. -/
theorem ph_canon_off (v : String → Nat) (h : HLayB v) (aenv : ArrEnv) (m k : Nat)
    (hk : k < v "W3b") (u u' : Nat → Bool) (hag : ∀ q, q < v "cb" → u q = u' q) :
    ph (trip v true k) aenv m (canonOf (trip v true k) u) =
      ph (trip v true k) aenv m (canonOf (trip v true k) u') := by
  have hc := canon_offB v h k hk u u' hag
  have e : canonOf (trip v true k) u' =
      ((canonOf (trip v true k) u').1, (canonOf (trip v true k) u).2) := by rw [hc]
  rw [e]
  rfl

section tripsB
variable (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
  (h : HLayB v) (hf : ∀ k2 < v "W3b", TripFactsB v (arrAt aenv "Tanf") tb k2) (ms : Nat)
  {ι : Type} (S : Finset ι) (α : ι → ℂ) (mem : ι → Nat × Nat × Nat × Nat)
  (hmem : ∀ i ∈ S, (mem i).2.1 < 2 ^ v "w3" ∧ (mem i).2.2.1 < 2 ^ (v "W3b" * v "w3") ∧
    (mem i).2.2.2 < v "modulus")
include hv ht hb h hf hmem

/-- After `k` trips, forgetting the record bands of those trips, the state is the half's
family at the `k`-th accumulator, each amplitude times its product of trip phases. -/
theorem tripsB : ∀ k, k ≤ v "W3b" →
    forgetRest (v "dim") (recs (v "cb") (k * bandWidth v))
      (c_eval (tripsCmdB v aenv tb k)
        (superOf (v "dim") S α (fun i ↦
          hLabB v ms (mem i).1 (mem i).2.1 (mem i).2.2.1 (mem i).2.2.2))) =
    forgetRest (v "dim") (recs (v "cb") (k * bandWidth v))
      (superOf (v "dim") S
        (fun i ↦ α i * phiK v (arrAt aenv "Tanf") ms (mem i).2.2.2 (mem i).2.1 (mem i).2.2.1 k)
        (fun i ↦ hLabB v ms (mem i).1 (mem i).2.1 (mem i).2.2.1
          (accNB v (arrAt aenv "Tanf") (mem i).2.2.2 (mem i).2.1 (mem i).2.2.1 k)))
  | 0, _ => by
    show forgetRest (v "dim") (recs (v "cb") (0 * bandWidth v)) (c_eval Com.cskip _) = _
    simp only [Nat.zero_mul, recs, List.range_zero, List.map_nil, forgetRest_nil, phiK,
      mul_one, accNB]
    rfl
  | k + 1, hk => by
    have ih := tripsB k (by omega)
    have hh := h.all
    have hkl : k < v "W3b" := by omega
    have hks := ks_le v k hkl
    have hkw := kw_le v k (by omega)
    set Bk := recs (v "cb") (k * bandWidth v) with hBk
    set Bk1 := recs (v "cb") ((k + 1) * bandWidth v) with hBk1
    let Rk := recs (v "cb" + k * bandWidth v) (bandWidth v)
    have memBk (w : Nat) : w ∈ Bk ↔ v "cb" ≤ w ∧ w < v "cb" + k * bandWidth v := by
      rw [hBk, mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - v "cb", by omega, by omega⟩
    have memBk1 (w : Nat) : w ∈ Bk1 ↔ v "cb" ≤ w ∧ w < v "cb" + (k + 1) * bandWidth v := by
      rw [hBk1, mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - v "cb", by omega, by omega⟩
    have hk1 : (k + 1) * bandWidth v = k * bandWidth v + bandWidth v := Nat.succ_mul k _
    have memRk (w : Nat) : w ∈ Rk ↔
        v "cb" + k * bandWidth v ≤ w ∧ w < v "cb" + k * bandWidth v + bandWidth v := by
      show w ∈ recs _ _ ↔ _
      rw [mem_recs]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨w - (v "cb" + k * bandWidth v), by omega, by omega⟩
    have hBkdim : ∀ w ∈ Bk, w < v "dim" := fun w hw ↦ by
      have := (memBk w).mp hw; unfold slotB0 at hh; omega
    have hRkdim : ∀ w ∈ Rk, w < v "dim" := fun w hw ↦ by
      have := (memRk w).mp hw; unfold slotB0 at hh; omega
    let tanf := arrAt aenv "Tanf"
    let A : ι → ℂ := fun i ↦ α i * phiK v tanf ms (mem i).2.2.2 (mem i).2.1 (mem i).2.2.1 k
    let M : ι → Nat → Bool := fun i ↦
      hLabB v ms (mem i).1 (mem i).2.1 (mem i).2.2.1
        (accNB v tanf (mem i).2.2.2 (mem i).2.1 (mem i).2.2.1 k)
    let sigma := c_eval (tripsCmdB v aenv tb k)
      (superOf (v "dim") S α (fun i ↦
        hLabB v ms (mem i).1 (mem i).2.1 (mem i).2.2.1 (mem i).2.2.2))
    let wt : ι × ι → ℂ := fun p ↦ A p.1 * star (A p.2)
    have he : forgetRest (v "dim") Bk sigma = forgetRest (v "dim") Bk
        (∑ p ∈ S ×ˢ S, wt p • outerOf (v "dim") (M p.1) (M p.2)) := by
      rw [← Shor.ProgramAdapters.CircPairRail.superOf_pairs]
      exact ih
    let wk := trip v true k
    let mk := mB ms v k
    let L := cells wk mk
    have hL : Layout wk := (hf k hkl).req.layout
    have hslot := trB_slot v h k hkl
    have hmemL (p : Nat × Bool) (hp : p ∈ L) :
        (∃ t < 2 * v "w3", p.1 = v "addrBase" + t) ∨
        (∃ t < 2 ^ (2 * v "w3"), p.1 = v "ppBase" + t) ∨
        (∃ i < v "ell" + 1, p.1 = v "helpBase" + 3 * i) ∨
        (∃ i < v "ell" + 1, p.1 = v "helpBase" + 2 + 3 * i) ∨ p.1 = flag v ∨
        (∃ t < bandWidth v, p.1 = v "cb" + k * bandWidth v + t) ∨ p.1 = slotB v k := by
      simp only [L, cells, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
        wk, trB_addrBase, trB_w3, trB_ppBase, trB_helpBase, trB_ell, trB_flag, trB_bw] at hp
      rcases hp with ((((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl) |
        ⟨t, ht, rfl⟩) | rfl)
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, by rw [trB_cb]⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hslot)))))
    have hsB : hEnd v ≤ slotB v k ∧ slotB v k < v "dim" := by
      unfold slotB; unfold slotB0 at hh; unfold slotB0; omega
    have hLdim : ∀ p ∈ L, p.1 < v "dim" := by
      intro p hp
      rcases hmemL p hp with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨i, hi, e⟩ | ⟨i, hi, e⟩ | e |
        ⟨t, ht, e⟩ | e <;> rw [e] <;> unfold slotB0 at hh <;> omega
    have hdis : ∀ p ∈ L, ∀ w ∈ Bk, p.1 ≠ w := by
      intro p hp w hw
      have := (memBk w).mp hw
      rcases hmemL p hp with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨i, hi, e⟩ | ⟨i, hi, e⟩ | e |
        ⟨t, ht, e⟩ | e <;> rw [e] <;> unfold slotB0 at hh <;> omega
    have haccBand : ∀ q ∈ accBand wk, q < v "cb" := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have := List.mem_range.mp hj
      simp only [wk, trB_helpBase, trB_ell] at this ⊢
      omega
    have hdisA : ∀ w ∈ Bk, ∀ q ∈ accBand wk, q ≠ w := fun w hw q hq ↦ by
      have := (memBk w).mp hw; have := haccBand q hq; omega
    let Adm : (Nat → Bool) → Prop := fun u ↦
      Meets L u ∧ AvoidsBand (accBand wk) (accBad wk) u
    have hAdm : ∀ f f', (∀ w, w < v "dim" → w ∉ Bk → f w = f' w) → Adm f → Adm f' := by
      intro f f' hoff ⟨hm, ha⟩
      refine ⟨meets_invariant Bk L hLdim hdis f f' hoff hm, ?_⟩
      intro m hm' hpat
      apply ha m hm'
      intro p hp
      have hq := haccBand p.1 (List.fst_mem_of_mem_zipIdx hp)
      rw [hoff p.1 (by omega) (fun hw ↦ by have := (memBk _).mp hw; omega)]
      exact hpat p hp
    have hmemA : ∀ i ∈ S, Adm (M i) := by
      intro i hi
      obtain ⟨hx, hr, ha⟩ := hmem i hi
      have hlt := accNB_lt_pow v tanf tb h hf (mem i).2.2.2 (mem i).2.1 (mem i).2.2.1 ha hx k
        (by omega)
      refine ⟨hLabB_meets v h k hkl _ _ _ _ _, ?_⟩
      apply (acc_avoids_iff wk _).mpr
      rw [hLabB_accW v h k hkl _ _ _ _ _ hlt]
      exact accNB_lt v tanf tb h hf (mem i).2.2.2 (mem i).2.1 (mem i).2.2.1 ha hx k (by omega)
    have hmeet : ∀ p ∈ S ×ˢ S, wt p ≠ 0 → Adm (M p.1) ∧ Adm (M p.2) :=
      fun p hp _ ↦ ⟨hmemA p.1 (Finset.mem_product.mp hp).1, hmemA p.2 (Finset.mem_product.mp hp).2⟩
    have hpos : sigma.PosSemidef := c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _)
    have hsigma : Supported Adm sigma :=
      supported_and _ _ sigma
        (supported_of_satCells L hLdim sigma
          (satCells_of_marginal Bk hBkdim L hLdim hdis sigma hpos (S ×ˢ S) wt
            (fun p ↦ M p.1) (fun p ↦ M p.2) he (fun p hp hw ↦ ⟨(hmeet p hp hw).1.1,
              (hmeet p hp hw).2.1⟩)))
        (supported_avoids_of_marginal Bk (accBand wk) hBkdim
          (fun q hq ↦ by have := haccBand q hq; omega) hdisA (accBad wk) sigma hpos (S ×ˢ S)
          wt (fun p ↦ M p.1) (fun p ↦ M p.2) he (fun p hp hw ↦ (hmeet p hp hw).1.2))
    let pi : (Nat → Bool) → Nat → Bool := piKB v aenv ms k
    let kap : (Nat → Bool) → (Nat → Bool) → ℂ := fun u u' ↦
      ph wk aenv mk (canonOf wk u) * star (ph wk aenv mk (canonOf wk u'))
    have hkeep : ∀ u, Adm u → ∀ w ∈ Bk, pi u w = u w := by
      intro u _ w hw
      have := (memBk w).mp hw
      show outLabel wk mk _ _ _ _ w = u w
      rw [outLabelB_trip_low v h k (by omega) _ _ _ _ _ w this]
      exact testBit_bitWord u _ w (by show w < v "dim"; unfold slotB0 at hh; omega)
    have hpi : ∀ u u', Adm u → Adm u' → (∀ w, w < v "dim" → w ∉ Bk → u w = u' w) →
        ∀ w, w < v "dim" → w ∉ Bk → pi u w = pi u' w := by
      intro u u' _ _ hag w hw hwr
      have hoff (q : Nat) (hq : q < v "cb") : u q = u' q :=
        hag q (by omega) (fun hm ↦ by have := (memBk q).mp hm; omega)
      have hc := canon_offB v h k hkl u u' hoff
      show outL wk aenv mk (canonOf wk u) w = outL wk aenv mk (canonOf wk u') w
      unfold outL
      have e : canonOf wk u' = ((canonOf wk u').1, (canonOf wk u).2) := by rw [hc]
      rw [e]
      have hsw : swOf wk aenv ((canonOf wk u').1, (canonOf wk u).2) =
          swOf wk aenv (canonOf wk u) := rfl
      rw [hsw]
      apply outLabel_congr_z
      show (bitWord u (v "dim")).testBit w = (bitWord u' (v "dim")).testBit w
      rw [testBit_bitWord _ _ _ hw, testBit_bitWord _ _ _ hw]
      exact hag w hw hwr
    have hkap : ∀ f g f' g', Adm f → Adm g → Adm f' → Adm g' →
        (∀ w, w < v "dim" → w ∉ Bk → f w = f' w ∧ g w = g' w) → kap f g = kap f' g' := by
      intro f g f' g' _ _ _ _ hag
      have hf1 (q : Nat) (hq : q < v "cb") : f q = f' q :=
        (hag q (by omega) (fun hm ↦ by have := (memBk q).mp hm; omega)).1
      have hg1 (q : Nat) (hq : q < v "cb") : g q = g' q :=
        (hag q (by omega) (fun hm ↦ by have := (memBk q).mp hm; omega)).2
      show ph wk aenv mk (canonOf wk f) * star (ph wk aenv mk (canonOf wk g)) =
        ph wk aenv mk (canonOf wk f') * star (ph wk aenv mk (canonOf wk g'))
      rw [ph_canon_off v h aenv mk k hkl f f' hf1, ph_canon_off v h aenv mk k hkl g g' hg1]
    have hRkB : ∀ q ∈ HoareAddNoCarryCoherent.recs (wk "cb") (bandWidth wk), q ∈ Rk ++ Bk :=
      fun q hq ↦ List.mem_append_left _ hq
    have hRBdim : ∀ q ∈ Rk ++ Bk, q < wk "dim" := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hRkdim q hq
      · exact hBkdim q hq
    have rows : ∀ u u', Adm u → Adm u' →
        forgetRest (v "dim") (Rk ++ Bk)
          (evalLin (stepCmd v true aenv tb k) (outerOf (v "dim") u u')) =
          forgetRest (v "dim") (Rk ++ Bk) (kap u u' • outerOf (v "dim") (pi u) (pi u')) := by
      intro u u' hu hu'
      exact row_clean 0 (tripCtxB c v k) wk aenv (tripCtxB_values c v hv k)
        (fun n ↦ by rw [tripCtxB_arr]; exact ht n) hL (by show 0 < v "modulus"; omega) mk
        (stepCmd v true aenv tb k)
        (fun g ↦ tripB_blockAt 0 c v aenv tb hv ht hb k (hf k hkl) mk (mB_lt ms v k) g)
        (Rk ++ Bk) hRkB hRBdim u u' hu.1 hu'.1 ((acc_avoids_iff wk u).mp hu.2)
        ((acc_avoids_iff wk u').mp hu'.2)
    have hstage := marginal_stage Bk Rk hBkdim hRkdim Adm hAdm
      (evalLin (stepCmd v true aenv tb k)) kap pi hkeep hpi hkap rows sigma hsigma (S ×ˢ S) wt
      (fun p ↦ M p.1) (fun p ↦ M p.2) hmeet he
    have hfin : ∀ i ∈ S, pi (M i) = hLabB v ms (mem i).1 (mem i).2.1 (mem i).2.2.1
        (accNB v tanf (mem i).2.2.2 (mem i).2.1 (mem i).2.2.1 (k + 1)) := by
      intro i hi
      obtain ⟨hx, hr, ha⟩ := hmem i hi
      exact piKB_hLabB v aenv h k hkl ms _ _ _ _ hx hr
        (accNB_lt_pow v tanf tb h hf (mem i).2.2.2 (mem i).2.1 (mem i).2.2.1 ha hx k (by omega))
    have hph : ∀ i ∈ S, ph wk aenv mk (canonOf wk (M i)) =
        phK v tanf ms (mem i).2.2.2 (mem i).2.1 (mem i).2.2.1 k := by
      intro i hi
      obtain ⟨hx, hr, ha⟩ := hmem i hi
      exact ph_hLabB v aenv h k hkl ms _ _ _ _ hx
        (accNB_lt_pow v tanf tb h hf (mem i).2.2.2 (mem i).2.1 (mem i).2.2.1 ha hx k (by omega))
    have hsub : ∀ w ∈ Rk ++ Bk, w ∈ Bk1 := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · have := (memRk w).mp hw
        exact (memBk1 w).mpr ⟨by omega, by omega⟩
      · have := (memBk w).mp hw
        exact (memBk1 w).mpr ⟨by omega, by omega⟩
    have hfit : ∀ w ∈ Rk ++ Bk, w < v "dim" := hRBdim
    rw [tripsCmdB_succ, FormalRV.Framework.BaseCom.c_eval_useq]
    show forgetRest (v "dim") Bk1 (c_eval (stepCmd v true aenv tb k) sigma) = _
    rw [← forgetRest_absorb_subset (v "dim") _ Bk1 hsub hfit
      (c_eval (stepCmd v true aenv tb k) sigma)]
    change forgetRest (v "dim") Bk1 (forgetRest (v "dim") (Rk ++ Bk)
      (evalLin (stepCmd v true aenv tb k) sigma)) = _
    rw [hstage, forgetRest_absorb_subset (v "dim") _ Bk1 hsub hfit, Shor.ProgramAdapters.CircPairRail.superOf_pairs]
    refine congrArg _ (Finset.sum_congr rfl (fun p hp ↦ ?_))
    obtain ⟨h1p, h2p⟩ := Finset.mem_product.mp hp
    rw [hfin p.1 h1p, hfin p.2 h2p]
    congr 1
    show (A p.1 * star (A p.2)) * (ph wk aenv mk (canonOf wk (M p.1)) *
      star (ph wk aenv mk (canonOf wk (M p.2)))) = _
    rw [hph p.1 h1p, hph p.2 h2p]
    simp only [A, phiK, star_mul']
    ring

end tripsB

#verify_clean accNB_lt
#verify_clean piKB_hLabB
#verify_clean ph_hLabB
#verify_clean tripB_blockAt
#verify_clean canon_offB
#verify_clean ph_canon_off
#verify_clean tripsB

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
