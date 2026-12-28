import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedCall
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddSupport
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame

/-!
# A loop of measuring rows with consecutive record bands

This module proves `margLoop` and `margLoopFrom`: a loop whose cell `k` records into its own band of
consecutive record wires, and which neither reads nor writes the earlier records (`BandFrame` over
the records before it), can forget all records at the end. The loop is sequenced by
`MargAction.afterS`, one cell at a time; `st k` is the word before cell `k` with the records
cleared, and `margLoopFrom` starts after earlier records.
-/

set_option autoImplicit false

/-! ### A loop of measuring rows with consecutive record bands

Cell `k` records into `[off k, off (k + 1))`. Every cell neither reads nor writes the earlier
records (`BandFrame` over `[c0, off k)`, where `c0` is the first record wire of the whole
command), so all records can be forgotten at the end. The loop is sequenced by
`MargAction.afterS`, one cell at a time. `margLoopFrom` starts from any positive state whose
records `[c0, off 0)` were forgotten; `margLoop` is the case of a superposition of words, no
earlier record and bands of one width. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix
open scoped ComplexOrder

theorem gapRest_empty (dim a : Nat) (ha : a ≤ dim) : restWires dim (gapWires dim a a) = [] :=
  List.eq_nil_iff_forall_not_mem.mpr (fun w hw ↦ by have := (mem_gapRest ha w).mp hw; omega)

/-- **The measured loop, after earlier records.** `st k` is the word before cell `k`, records
cleared. -/
theorem margLoopFrom {dim c0 : Nat} (off : Nat → Nat) (C : Nat → BaseCom dim)
    (inp out st : Nat → Nat → Nat) :
    ∀ (n : Nat), (∀ k, k ≤ n → c0 ≤ off k) → (∀ k, k < n → off k ≤ off (k + 1)) →
    off n ≤ dim →
    (∀ k, k < n → MargAction (C k) (inp k)
      (restWires dim (gapWires dim (off k) (off (k + 1)))) (out k)) →
    (∀ k, k < n → BandFrame (inp k) c0 (off k)) →
    (∀ k, k < n → BandFrame (out k) c0 (off k)) →
    (∀ k, k < n → ∀ x, x < 2 ^ dim → inp k x = x →
      ∀ w, off k ≤ w → w < off (k + 1) → (out k x).testBit w = false) →
    (∀ k, k < n → ∀ z, z < 2 ^ dim → st k z < 2 ^ dim ∧ inp k (st k z) = st k z) →
    (∀ k, k < n → ∀ z, st (k + 1) z = out k (st k z)) →
    ∀ (ρ : DensityMat dim), ρ.PosSemidef → ∀ α : Nat → ℂ,
    forgetRest dim (restWires dim (gapWires dim c0 (off 0))) ρ =
      wordKet dim (st 0) α * (wordKet dim (st 0) α)ᴴ →
    forgetRest dim (restWires dim (gapWires dim c0 (off n)))
      (c_eval ((List.range n).foldl (fun a k ↦ Com.useq a (C k)) Com.cskip) ρ) =
      wordKet dim (st n) α * (wordKet dim (st n) α)ᴴ := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ ρ _ α h
    exact h
  | succ n ih =>
    intro h0 hm hd hC hI hO hR hu hst ρ hρ α hret
    have hle := hm n (by omega)
    have hd' : off n ≤ dim := by omega
    have IH := ih (fun k hk ↦ h0 k (by omega)) (fun k hk ↦ hm k (by omega)) hd'
      (fun k hk ↦ hC k (by omega)) (fun k hk ↦ hI k (by omega))
      (fun k hk ↦ hO k (by omega)) (fun k hk ↦ hR k (by omega)) (fun k hk ↦ hu k (by omega))
      (fun k hk ↦ hst k (by omega)) ρ hρ α hret
    have hB : ∀ w ∈ restWires dim (gapWires dim c0 (off n)), c0 ≤ w ∧ w < off n :=
      fun w hw ↦ (mem_gapRest hd' w).mp hw
    have hRn : ∀ w ∈ restWires dim (gapWires dim (off n) (off (n + 1))),
        off n ≤ w ∧ w < off (n + 1) := fun w hw ↦ (mem_gapRest hd w).mp hw
    have hρ' := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
      ((List.range n).foldl (fun a k ↦ Com.useq a (C k)) Com.cskip) _ hρ
    have s := (hC n (by omega)).afterS (fun x ↦ inp n x = x) (gapRest_lt hd) (gapRest_lt hd')
      (fun w hw ↦ (hI n (by omega)).setFrame (hB w hw).1 (hB w hw).2)
      (fun _ _ hx ↦ hx) (fun x _ _ w hw ↦ (hO n (by omega)).1 x w (hB w hw).1 (hB w hw).2)
      (fun x _ _ ↦ (hO n (by omega)).clr _ hB x)
      (fun x hx hi w hw ↦ hR n (by omega) x hx hi w (hRn w hw).1 (hRn w hw).2)
      _ hρ' α (st n) (fun z hz ↦ hu n (by omega) z hz) IH
    have hfun : (fun z ↦ out n (st n z)) = st (n + 1) :=
      funext (fun z ↦ (hst n (by omega) z).symm)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq,
      forgetRest_perm dim (gapRest_split2 (a := c0) (b := off n) (c := off (n + 1))
        (h0 n (by omega)) hle hd), s, hfun]

/-- **The measured loop.** `st k` is the word before cell `k`, records cleared; cell `k`
records into `[cb + k·M, cb + k·M + M)`. -/
theorem margLoop {dim cb M : Nat} (C : Nat → BaseCom dim) (inp out st : Nat → Nat → Nat) :
    ∀ (n : Nat), cb + n * M ≤ dim →
    (∀ k, k < n → MargAction (C k) (inp k)
      (restWires dim (gapWires dim (cb + k * M) (cb + k * M + M))) (out k)) →
    (∀ k, k < n → BandFrame (inp k) cb (cb + k * M)) →
    (∀ k, k < n → BandFrame (out k) cb (cb + k * M)) →
    (∀ k, k < n → ∀ x, x < 2 ^ dim → inp k x = x →
      ∀ w, cb + k * M ≤ w → w < cb + k * M + M → (out k x).testBit w = false) →
    (∀ k, k < n → ∀ z, z < 2 ^ dim → st k z < 2 ^ dim ∧ inp k (st k z) = st k z) →
    (∀ k, k < n → ∀ z, st (k + 1) z = out k (st k z)) →
    ∀ α : Nat → ℂ,
    forgetRest dim (restWires dim (gapWires dim cb (cb + n * M)))
      (c_eval ((List.range n).foldl (fun a k ↦ Com.useq a (C k)) Com.cskip)
        (wordKet dim (st 0) α * (wordKet dim (st 0) α)ᴴ)) =
      wordKet dim (st n) α * (wordKet dim (st n) α)ᴴ := by
  intro n hd hC hI hO hR hu hst α
  have e : ∀ k, cb + (k + 1) * M = cb + k * M + M := fun k ↦ by
    rw [Nat.succ_mul, Nat.add_assoc]
  exact margLoopFrom (c0 := cb) (fun k ↦ cb + k * M) C inp out st n
    (fun k _ ↦ Nat.le_add_right _ _)
    (fun k _ ↦ by
      show cb + k * M ≤ cb + (k + 1) * M
      rw [e]; exact Nat.le_add_right _ _) hd
    (fun k hk ↦ by
      show MargAction (C k) (inp k)
        (restWires dim (gapWires dim (cb + k * M) (cb + (k + 1) * M))) (out k)
      rw [e]; exact hC k hk) hI hO
    (fun k hk x hx hi w h1 h2 ↦ hR k hk x hx hi w h1 (by
      have h2' : w < cb + (k + 1) * M := h2
      rw [e] at h2'; exact h2')) hu hst
    (wordKet dim (st 0) α * (wordKet dim (st 0) α)ᴴ) (wordKet_posSemidef dim (st 0) α) α
    (by
      show forgetRest dim (restWires dim (gapWires dim cb (cb + 0 * M))) _ = _
      rw [Nat.zero_mul, Nat.add_zero, gapRest_empty dim cb (by omega), forgetRest_nil])

#verify_clean margLoopFrom
#verify_clean margLoop

end FormalRV.Audit.SharedGadgets.FullState
