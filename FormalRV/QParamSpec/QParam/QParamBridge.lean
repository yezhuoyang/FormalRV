import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Shor.ProgramAdapters.BaseComCPTP

/-!
# The record band's wire list, and the core's band projector on it

`c[0,n)` with record base `rec` is the wire list `recWires rec n = [rec, …, rec+n-1]`. On it the
core's band projector `bandProj` (`QParamSpec/QParam/QParamMeaning.lean`) is a plain `List.range`
fold (`bandProj_recWires`), so a record band supports a state as soon as each of its wires does
(`bandProj_recWires_support`). `recWires_nodup` and `recWires_append` are the list facts a
record-band argument needs, and `pmMat_true_is_djs_cell` pins the core's `|−⟩` cell to the matrix
`H · P₁ · H`.

The examples' own read-offs are tied to the core where they are defined: Deutsch–Jozsa's
`recProj`/`probAllRecordsZero`/`minusProj` in `Examples/DJ/GadgetSpec.lean` (`djRecProj_eq`,
`dj_probAllRecordsZero_is_bandReadsProb`, `minusProj_is_pmProj`) and Grover's `readsProb` in
`Examples/Grover/GadgetSpec.lean` (`grover_readsProb_eq`). The readout statements of the shared
audit (`Audit/Semantic/Shared/Readout`) and the papers' outcome rows use `recWires` and
`bandProj_recWires_support`.

Every non-trivial step is a reused lemma: Mathlib's `List.Perm.prod_eq'`,
`Commute.list_prod_right` and `IsIdempotentElem.mul_of_commute`, and the repository's
`pad_u_disjoint_comm'`, `BaseComCPTP.proj_conjTranspose` and `BaseUCom.proj_mul_proj`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Bridge

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework Matrix

/-! ## §1 The wire list a `c` band names

`c[0,n)` with record base `rec` is wires `[rec, rec+1, …, rec+n-1]` — record-relative in the spec,
absolute on the rail. -/

/-- The wires of `c[0, n)` at record base `rec`. -/
def recWires (rec n : Nat) : List Nat := (List.range n).map (fun j => rec + j)

/-- **The core's band projector, on a record band, is a plain `List.range` fold.**
    This is the shape both lanes wrote by hand. -/
theorem bandProj_recWires (dim rec n : Nat) (bitAt : Nat → Bool) :
    bandProj dim (recWires rec n) bitAt
      = (List.range n).foldl (fun M i => M * BaseUCom.proj (rec + i) dim (bitAt i)) 1 := by
  classical
  -- Fold over `List.range' k m`: the element and the `zipIdx` counter stay locked together, so the
  -- pair is `(rec + i, i)` at every step.
  have key : ∀ (m k : Nat) (P : Square dim),
      (((List.range' k m).map (fun j => rec + j)).zipIdx k).foldl
          (fun P p => P * BaseUCom.proj p.1 dim (bitAt p.2)) P
        = (List.range' k m).foldl (fun M i => M * BaseUCom.proj (rec + i) dim (bitAt i)) P := by
    intro m
    induction m with
    | zero => intro k P; rfl
    | succ t ih => intro k P; simpa using! ih (k + 1) (P * BaseUCom.proj (rec + k) dim (bitAt k))
  simpa [bandProj, recWires, List.range_eq_range'] using key n 0 1

/-- **A record band supports a state as soon as each of its wires does.**

The `outcomes` companion of `padBand_stabilises`, on the shape the lanes actually have.  A Born
read is `trace (P * ρ)`, so a `Pr[…] = 1` line needs the one-sided `P * ρ = ρ`; and what a lane
proves is per-wire (`FormalRV.Examples.DJ.Spec.proj_minusAt_eq`, `Grover.ZeroAt`).  Going through
`bandProj_recWires` turns the band into a plain `List.range` fold, so this is an induction on `n`
and nothing else — no `zipIdx`, no `Nodup`, no commutation. -/
theorem range_foldl_proj_support {dim : Nat} (ρ : Square dim) (base : Nat) (bitAt : Nat → Bool) :
    ∀ n : Nat, (∀ i, i < n → BaseUCom.proj (base + i) dim (bitAt i) * ρ = ρ) →
      (List.range n).foldl (fun M i => M * BaseUCom.proj (base + i) dim (bitAt i)) 1 * ρ = ρ
  | 0, _ => by simp
  | (m + 1), h => by
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Matrix.mul_assoc, h m (by omega)]
      exact range_foldl_proj_support ρ base bitAt m (fun i hi => h i (by omega))

/-- …stated directly on the band projector a `Pr[…]` reads. -/
theorem bandProj_recWires_support {dim : Nat} (ρ : Square dim) (base n : Nat)
    (bitAt : Nat → Bool)
    (h : ∀ i, i < n → BaseUCom.proj (base + i) dim (bitAt i) * ρ = ρ) :
    bandProj dim (recWires base n) bitAt * ρ = ρ := by
  rw [bandProj_recWires]
  exact range_foldl_proj_support ρ base bitAt n h

/-! ## §2 The band projector is A Hermitian idempotent — from the core, not re-proved

An earlier revision of this file carried its own `prod_conjTranspose`, `prod_idem`,
`bandFactors`, `bandFactors_pairwise` and a bespoke `trace_sandwich_eq`.  All of that has moved
into `FormalRV/QParamSpec/QParam/QParamMeaning.lean` §1c and been generalised from `bandProj` to
`padBand`, so
it now serves every `Writer` flavour — `|0⟩`/`|e⟩` bands and `|+⟩`/`|−⟩` bands alike — instead of
only the computational-basis one.  A bridge should alias, not own theory. -/

/-- The record band never repeats a wire. -/
theorem recWires_nodup (rec n : Nat) : (recWires rec n).Nodup :=
  List.Nodup.map (fun _ _ hab => by omega) List.nodup_range

/-- Two adjacent record bands are one: `[a, a+m)` followed by `[a+m, a+m+k)` is `[a, a+m+k)`. -/
theorem recWires_append (a m k : Nat) :
    recWires a m ++ recWires (a + m) k = recWires a (m + k) := by
  simp only [recWires]
  rw [List.range_add, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) rfl (List.map_congr_left (fun j _ => ?_))
  simp [Nat.add_assoc]

/-- One more record wire: `[r, r+t+1)` is `[r, r+t)` followed by `r + t`. -/
theorem recWires_succ (r t : Nat) : recWires r (t + 1) = recWires r t ++ [r + t] := by
  simp [recWires, List.range_succ]

theorem recWires_length (r t : Nat) : (recWires r t).length = t := by
  simp [recWires]

/-! ## §3 The `|−⟩` primitive — one definition, not two

`|+⟩`/`|−⟩` are §6 primitive writers of the grammar, so the core owns them (`pmProj`, `pmMat`).
Deutsch–Jozsa's `minusProj` is the same term as `pmProj … true` (`minusProj_is_pmProj`, in
`Examples/DJ/GadgetSpec.lean`). -/

/-- **The 2×2 cell** — the core's `pmMat true` is `H · P₁ · H`, the matrix Deutsch–Jozsa's
    `minusProj_eq_pad` names.  With `minusProj_is_pmProj` that pins both levels: the operator and
    the cell it pads. -/
theorem pmMat_true_is_djs_cell :
    pmMat true = rotation (Real.pi / 2) 0 Real.pi
      * BaseUCom.bool_to_matrix true * rotation (Real.pi / 2) 0 Real.pi := rfl

end FormalRV.QParamSpec.QParamSpec.Bridge
