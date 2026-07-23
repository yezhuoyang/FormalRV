/-
  FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork — a REUSABLE finite
  wire-permutation → SWAP-network gate.
  ════════════════════════════════════════════════════════════════════════════

  Round 79, Deliverable A.  The `permState (wireBasisPerm dim π)` data-band
  placement used in `EHMulInitPrep` (Round 78) is an INDUCED BASIS PERMUTATION,
  not a `uc_eval` gate.  This file closes that gap GENERICALLY: for ANY finite
  wire permutation `π : Equiv.Perm (Fin dim)` it produces a REAL syntactic
  circuit `wirePermSwapGate dim π` — a SWAP network built only from `Gate.I`,
  `swapPair` and `Gate.seq` (predicate `SwapNet`, no `permGate`, no
  `Fintype.equivOfCardEq`, no ancilla) — whose `uc_eval` action is EXACTLY the
  induced basis permutation:

      uc_eval (Gate.toUCom dim (wirePermSwapGate dim π)) * s
        = permState (wireBasisPerm dim π).symm s                    (any state s)

  and, on an `f_to_vec` basis vector,

      uc_eval (Gate.toUCom dim (wirePermSwapGate dim π)) * f_to_vec dim F
        = f_to_vec dim (extendBool dim ((fun i => F i.val) ∘ π)).

  METHOD (no `Classical`-free obstruction; only the prelude axioms).  Every
  permutation of a finite type is a product of transpositions
  (`Equiv.Perm.swap_induction_on`).  We lift that induction to gates: `1 ↦
  Gate.I`, and `Equiv.swap x y * f ↦ Gate.seq (swapPair x.val y.val) G_f`.  The
  bridge `applyFin (swapPair a b) φ = φ ∘ Equiv.swap ⟨a⟩ ⟨b⟩` plus
  `applyFin (Gate.seq A B) = applyFin B ∘ applyFin A` gives, by induction, a gate
  `G` with the classical action `applyFin G φ = φ ∘ π` for EVERY `φ`.  Since both
  `gateToPerm G` and `wireBasisPerm π` are the SAME `(funboolEquiv dim).permCongr`
  of their respective `Fin dim → Bool` actions, `applyFin G = (· ∘ π)` forces
  `gateToPerm G = wireBasisPerm π`, and `uc_eval_eq_permState` finishes.

  The witness gate is selected with `Classical.choose` from the existence proof,
  but the predicate `SwapNet` is carried through, so `wirePermSwapGate` is
  PROVABLY a swap network (`wirePermSwapGate_isSwapNet`) — an honest circuit, not
  a repackaged cardinality bijection.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.SelectedCosetFootprintSuperposition
import FormalRV.Shor.GidneyInPlace.InPlace.Def.InPlace
import FormalRV.Shor.GidneyInPlace.Gate.Spec.UCEvalBridge
import FormalRV.Shor.GidneyInPlace.InPlace.Proof.Legs.InPlaceReverseLeg
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework (uc_eval f_to_vec)
open FormalRV.Shor.GidneyInPlace.InPlace (swapPair applyNat_swapPair)
open FormalRV.Shor.GidneyInPlace.GatePerm
  (gateToPerm gateClassicalPerm gateClassicalPerm_apply applyFin extendBool funboolEquiv)
open FormalRV.Shor.GidneyInPlace.UCEvalBridge (uc_eval_eq_permState)
open FormalRV.Shor.GidneyInPlace.InPlaceReverseLeg (extendBool_applyFin)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.SelectedCosetFootprintSuperposition
  (wireBasisPerm wireBoolPerm permState_wireBasisPerm_f_to_vec)

/-! ### §1. `SwapNet` — the honesty predicate: a gate built only from `Gate.I`/`swapPair`/`Gate.seq`. -/

/-- A `Gate` is a **SWAP network**: `Gate.I`, or `swapPair a b` prepended (via `Gate.seq`) to
    a smaller swap network.  This pins `wirePermSwapGate` down as a genuine swap circuit — no
    `permGate`, no `Fintype.equivOfCardEq`, no ancilla. -/
inductive SwapNet : Gate → Prop
  | id : SwapNet Gate.I
  | cons (a b : Nat) (g : Gate) : SwapNet g → SwapNet (Gate.seq (swapPair a b) g)

/-! ### §2. Gate-level building blocks: `applyFin` on `swapPair` and on `Gate.seq`. -/

/-- `swapPair a b` is well-typed at `dim` iff both wires are in range and distinct. -/
theorem swapPair_wellTyped (a b dim : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    Gate.WellTyped dim (swapPair a b) := by
  refine ⟨⟨ha, hb, hab⟩, ⟨hb, ha, fun h => hab h.symm⟩, ha, hb, hab⟩

/-- **`applyFin` of a `swapPair` is precomposition by the `Fin`-level `Equiv.swap`.** -/
theorem applyFin_swapPair (a b dim : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (φ : Fin dim → Bool) :
    applyFin (swapPair a b) dim φ = φ ∘ Equiv.swap (⟨a, ha⟩ : Fin dim) ⟨b, hb⟩ := by
  funext i
  show Gate.applyNat (swapPair a b) (extendBool dim φ) i.val
    = φ (Equiv.swap (⟨a, ha⟩ : Fin dim) ⟨b, hb⟩ i)
  rw [applyNat_swapPair a b hab (extendBool dim φ) i.val, Equiv.swap_apply_def]
  by_cases hia : i.val = a
  · have hix : i = (⟨a, ha⟩ : Fin dim) := Fin.ext hia
    rw [if_pos hia, if_pos hix]
    show extendBool dim φ b = φ ⟨b, hb⟩
    simp only [extendBool, dif_pos hb]
  · by_cases hib : i.val = b
    · have hiy : i = (⟨b, hb⟩ : Fin dim) := Fin.ext hib
      rw [if_neg hia, if_pos hib, if_neg (fun h => hia (by rw [h])), if_pos hiy]
      show extendBool dim φ a = φ ⟨a, ha⟩
      simp only [extendBool, dif_pos ha]
    · rw [if_neg hia, if_neg hib,
          if_neg (fun h => hia (by rw [h])), if_neg (fun h => hib (by rw [h]))]
      show extendBool dim φ i.val = φ i
      simp only [extendBool, dif_pos i.isLt]

/-- **`applyFin` of a `Gate.seq` composes the two classical actions** (`A` first). -/
theorem applyFin_seq (A B : Gate) (dim : Nat) (hA : Gate.WellTyped dim A) (φ : Fin dim → Bool) :
    applyFin (Gate.seq A B) dim φ = applyFin B dim (applyFin A dim φ) := by
  funext i
  show Gate.applyNat (Gate.seq A B) (extendBool dim φ) i.val
    = Gate.applyNat B (extendBool dim (applyFin A dim φ)) i.val
  rw [Gate.applyNat_seq, extendBool_applyFin A dim hA φ]

/-! ### §3. Existence of a swap-network gate realizing an arbitrary wire permutation. -/

/-- **Every finite wire permutation is realized by a swap network** (existence with `SwapNet` and
    `WellTyped` witnesses).  Proved by `Equiv.Perm.swap_induction_on`: `1 ↦ Gate.I`, and
    `Equiv.swap x y * f ↦ Gate.seq (swapPair x.val y.val) G_f`.  The classical action is
    `applyFin G φ = φ ∘ π`. -/
theorem exists_swapNet (dim : Nat) (hdim : 0 < dim) (π : Equiv.Perm (Fin dim)) :
    ∃ G : Gate, SwapNet G ∧ Gate.WellTyped dim G ∧
      ∀ φ : Fin dim → Bool, applyFin G dim φ = φ ∘ π := by
  refine Equiv.Perm.swap_induction_on π ⟨Gate.I, SwapNet.id, hdim, ?_⟩ ?_
  · intro φ; funext i
    show Gate.applyNat Gate.I (extendBool dim φ) i.val = (φ ∘ ⇑(1 : Equiv.Perm (Fin dim))) i
    simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq]
    show extendBool dim φ i.val = φ i
    simp only [extendBool, dif_pos i.isLt]
  · rintro f x y hxy ⟨G, hnet, hwt, hact⟩
    refine ⟨Gate.seq (swapPair x.val y.val) G, SwapNet.cons _ _ _ hnet,
      ⟨swapPair_wellTyped x.val y.val dim x.isLt y.isLt (fun h => hxy (Fin.ext h)), hwt⟩, ?_⟩
    intro φ
    rw [applyFin_seq (swapPair x.val y.val) G dim
          (swapPair_wellTyped x.val y.val dim x.isLt y.isLt (fun h => hxy (Fin.ext h))) φ,
        applyFin_swapPair x.val y.val dim x.isLt y.isLt (fun h => hxy (Fin.ext h)) φ, hact]
    funext i
    show φ (Equiv.swap x y (f i)) = φ ((Equiv.swap x y * f) i)
    rfl

/-! ### §4. The chosen gate and its faithfulness. -/

/-- **The wire-permutation SWAP-network gate.**  A concrete `Gate` (a swap network — see
    `wirePermSwapGate_isSwapNet`) realizing `π`, chosen from `exists_swapNet`.  NOT a `permGate`. -/
noncomputable def wirePermSwapGate (dim : Nat) (hdim : 0 < dim) (π : Equiv.Perm (Fin dim)) : Gate :=
  Classical.choose (exists_swapNet dim hdim π)

theorem wirePermSwapGate_isSwapNet (dim : Nat) (hdim : 0 < dim) (π : Equiv.Perm (Fin dim)) :
    SwapNet (wirePermSwapGate dim hdim π) :=
  (Classical.choose_spec (exists_swapNet dim hdim π)).1

theorem wirePermSwapGate_wellTyped (dim : Nat) (hdim : 0 < dim) (π : Equiv.Perm (Fin dim)) :
    Gate.WellTyped dim (wirePermSwapGate dim hdim π) :=
  (Classical.choose_spec (exists_swapNet dim hdim π)).2.1

theorem wirePermSwapGate_applyFin (dim : Nat) (hdim : 0 < dim) (π : Equiv.Perm (Fin dim))
    (φ : Fin dim → Bool) :
    applyFin (wirePermSwapGate dim hdim π) dim φ = φ ∘ π :=
  (Classical.choose_spec (exists_swapNet dim hdim π)).2.2 φ

/-- **The gate's basis permutation IS `wireBasisPerm π`.**  Both are `(funboolEquiv dim).permCongr`
    of their `Fin dim → Bool` action; `applyFin = (· ∘ π)` (§4) forces equality. -/
theorem wirePermSwapGate_gateToPerm (dim : Nat) (hdim : 0 < dim) (π : Equiv.Perm (Fin dim)) :
    gateToPerm (wirePermSwapGate dim hdim π) dim (wirePermSwapGate_wellTyped dim hdim π)
      = wireBasisPerm dim π := by
  have hcl : gateClassicalPerm (wirePermSwapGate dim hdim π) dim
      (wirePermSwapGate_wellTyped dim hdim π) = wireBoolPerm dim π := by
    apply Equiv.ext
    intro φ
    rw [gateClassicalPerm_apply, wirePermSwapGate_applyFin dim hdim π φ]
    rfl
  show (funboolEquiv dim).permCongr _ = (funboolEquiv dim).permCongr (wireBoolPerm dim π)
  rw [hcl]

/-! ### §5. THE HEADLINE — the `uc_eval` weld (Deliverable A). -/

/-- **★★★ Deliverable A (generic) — the wire-permutation SWAP-network weld.**  Applying the real
    swap-network circuit `wirePermSwapGate dim π` to ANY state `s` acts EXACTLY as the induced
    basis permutation `permState (wireBasisPerm dim π).symm`.  This is a REAL `uc_eval` gate — the
    `permState (wireBasisPerm …)` placement of Round 78 is now a circuit. -/
theorem wirePermSwapGate_uc_eval (dim : Nat) (hdim : 0 < dim) (π : Equiv.Perm (Fin dim))
    (s : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    uc_eval (Gate.toUCom dim (wirePermSwapGate dim hdim π)) * s
      = permState (wireBasisPerm dim π).symm s := by
  rw [uc_eval_eq_permState (wirePermSwapGate dim hdim π) dim (wirePermSwapGate_wellTyped dim hdim π) s,
      wirePermSwapGate_gateToPerm dim hdim π]

/-- **★★ Deliverable A (basis-vector form).**  On an `f_to_vec` basis state the weld reindexes the
    wires by `π`: the result is `f_to_vec` of `F` precomposed with `π`. -/
theorem wirePermSwapGate_uc_eval_f_to_vec (dim : Nat) (hdim : 0 < dim) (π : Equiv.Perm (Fin dim))
    (F : Nat → Bool) :
    uc_eval (Gate.toUCom dim (wirePermSwapGate dim hdim π)) * f_to_vec dim F
      = f_to_vec dim (extendBool dim ((fun i => F i.val) ∘ π)) := by
  rw [wirePermSwapGate_uc_eval dim hdim π (f_to_vec dim F), permState_wireBasisPerm_f_to_vec]

/-! ### §6. Verification. -/

#verify_clean FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork.exists_swapNet
#verify_clean FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork.wirePermSwapGate_gateToPerm
#verify_clean FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork.wirePermSwapGate_uc_eval
#verify_clean FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork.wirePermSwapGate_uc_eval_f_to_vec

end FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork
