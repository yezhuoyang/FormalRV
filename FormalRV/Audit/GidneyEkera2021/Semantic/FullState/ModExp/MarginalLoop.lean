import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedCall

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### A loop of measuring rows with consecutive record bands

Cell `k` records into `[cb + k·M, cb + k·M + M)`. Every cell neither reads nor writes the earlier
bands (`BandFrame` over `[cb, cb + k·M)`), so all records can be forgotten at the end. The loop
is sequenced by `MargAction.afterS`, one cell at a time. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open GEWordContract
open Matrix

theorem gapRest_empty (dim a : Nat) (ha : a ≤ dim) : restWires dim (gapWires dim a a) = [] :=
  List.eq_nil_iff_forall_not_mem.mpr (fun w hw ↦ by have := (mem_gapRest ha w).mp hw; omega)

/-- ★★ **The measured loop.** `st k` is the word before cell `k`, records cleared. -/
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
  intro n
  induction n with
  | zero =>
    intro hd _ _ _ _ _ _ α
    rw [Nat.zero_mul, Nat.add_zero, gapRest_empty dim cb (by omega), forgetRest_nil]
    rfl
  | succ n ih =>
    intro hd hC hI hO hR hu hst α
    have e : cb + (n + 1) * M = cb + n * M + M := by rw [Nat.succ_mul, Nat.add_assoc]
    rw [e] at hd
    have hd' : cb + n * M ≤ dim := by omega
    have IH := ih hd' (fun k hk ↦ hC k (by omega)) (fun k hk ↦ hI k (by omega))
      (fun k hk ↦ hO k (by omega)) (fun k hk ↦ hR k (by omega)) (fun k hk ↦ hu k (by omega))
      (fun k hk ↦ hst k (by omega)) α
    have hB : ∀ w ∈ restWires dim (gapWires dim cb (cb + n * M)), cb ≤ w ∧ w < cb + n * M :=
      fun w hw ↦ (mem_gapRest hd' w).mp hw
    have hRn : ∀ w ∈ restWires dim (gapWires dim (cb + n * M) (cb + n * M + M)),
        cb + n * M ≤ w ∧ w < cb + n * M + M := fun w hw ↦ (mem_gapRest hd w).mp hw
    have hρ := c_eval_posSemidef ((List.range n).foldl (fun a k ↦ Com.useq a (C k)) Com.cskip)
      (wordKet_posSemidef dim (st 0) α)
    have s := (hC n (by omega)).afterS (fun x ↦ inp n x = x) (gapRest_lt hd) (gapRest_lt hd')
      (fun w hw ↦ (hI n (by omega)).setFrame (hB w hw).1 (hB w hw).2)
      (fun _ _ hx ↦ hx) (fun x _ _ w hw ↦ (hO n (by omega)).1 x w (hB w hw).1 (hB w hw).2)
      (fun x _ _ ↦ (hO n (by omega)).clr _ hB x)
      (fun x hx hi w hw ↦ hR n (by omega) x hx hi w (hRn w hw).1 (hRn w hw).2)
      _ hρ α (st n) (fun z hz ↦ hu n (by omega) z hz) IH
    have hfun : (fun z ↦ out n (st n z)) = st (n + 1) :=
      funext (fun z ↦ (hst n (by omega) z).symm)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq, e,
      forgetRest_perm dim (gapRest_split2 (a := cb) (b := cb + n * M) (c := cb + n * M + M)
        (by omega) (by omega) hd), s, hfun]

#verify_clean margLoop

end GEFullStatePilot
