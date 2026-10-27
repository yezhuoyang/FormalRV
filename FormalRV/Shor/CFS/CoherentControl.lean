/-
  FormalRV.Shor.CFS.CoherentControl — control an ARBITRARY `Gate` by one flag qubit.

  The `Gate` IR (`Core/Gate.lean`) is `I | X | CX | CCX | seq` with NO register-control constructor.
  A coherent `|e⟩`-multiplexed Shor oracle (see `COHERENT_ORACLE_TARGET.md`) needs to apply a whole
  fixed-`e` circuit CONDITIONED on a flag qubit.  This file adds that capability as a plain DEF (not a
  new inductive constructor): `controlGate flag anc g` lowers each primitive of `g` to its
  flag-controlled form —
      `X t → CX flag t`,  `CX c t → CCX flag c t`,  `CCX a b t → C3X(flag,a,b,t)` (via one shared
      ancilla `anc`: `CCX flag a anc ; CCX anc b t ; CCX flag a anc`),  `seq` structurally.
  Proven, axiom-clean:
    * `controlGate_applyNat` — `applyNat (controlGate flag anc g) f = if f flag then applyNat g f
      else f`, given `f anc = false`, `anc ≠ flag`, `flag`/`anc` disjoint from `g` (`Avoids`), `g`
      well-typed.
    * `controlGate_wellTyped` / `controlGate_tcount` — `WellTyped` at the same `dim`, and exact
      T-count (`controlTcount`: `CX→7`, `CCX→21`).
  Reuses only `Gate.applyNat`/`update`/`Gate.WellTyped`/`Gate.tcount`.  No bespoke semantics.
-/
import FormalRV.Arithmetic.Correctness
import FormalRV.Arithmetic.GateToUCom

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.Arithmetic

/-- `q` is not any qubit index touched by `g`. -/
def Avoids (q : Nat) : Gate → Prop
  | Gate.I => True
  | Gate.X t => q ≠ t
  | Gate.CX c t => q ≠ c ∧ q ≠ t
  | Gate.CCX a b c => q ≠ a ∧ q ≠ b ∧ q ≠ c
  | Gate.seq g₁ g₂ => Avoids q g₁ ∧ Avoids q g₂

/-- A qubit at or above a well-typed gate's dimension is disjoint from it — the standard way to obtain
    `Avoids` for a flag/ancilla placed ABOVE a circuit's register. -/
theorem wellTyped_avoids (dim q : Nat) (hq : dim ≤ q) :
    ∀ (g : Gate), Gate.WellTyped dim g → Avoids q g
  | Gate.I, _ => trivial
  | Gate.X t, hwt => by simp only [Gate.WellTyped] at hwt; simp only [Avoids]; omega
  | Gate.CX c t, hwt => by
      obtain ⟨h1, h2, _⟩ := hwt; exact ⟨by omega, by omega⟩
  | Gate.CCX a b c, hwt => by
      obtain ⟨h1, h2, h3, _⟩ := hwt; exact ⟨by omega, by omega, by omega⟩
  | Gate.seq g₁ g₂, hwt =>
      ⟨wellTyped_avoids dim q hq g₁ hwt.1, wellTyped_avoids dim q hq g₂ hwt.2⟩

/-- A gate that avoids `q` leaves qubit `q` unchanged. -/
theorem applyNat_avoids (q : Nat) :
    ∀ (g : Gate) (f : Nat → Bool), Avoids q g → Gate.applyNat g f q = f q
  | Gate.I, f, _ => rfl
  | Gate.X t, f, h => by simp only [Gate.applyNat, update]; rw [if_neg h]
  | Gate.CX c t, f, h => by simp only [Gate.applyNat, update]; rw [if_neg h.2]
  | Gate.CCX a b c, f, h => by simp only [Gate.applyNat, update]; rw [if_neg h.2.2]
  | Gate.seq g₁ g₂, f, h => by
      show Gate.applyNat g₂ (Gate.applyNat g₁ f) q = f q
      rw [applyNat_avoids q g₂ _ h.2]; exact applyNat_avoids q g₁ f h.1

/-- **Frame law**: a gate that avoids `q` commutes with an update at `q` (reuses core
    `Framework.update_comm`). -/
theorem applyNat_update_avoids (q : Nat) :
    ∀ (g : Gate) (f : Nat → Bool) (v : Bool), Avoids q g →
      Gate.applyNat g (update f q v) = update (Gate.applyNat g f) q v
  | Gate.I, f, v, _ => rfl
  | Gate.X t, f, v, h => by
      have hqt : q ≠ t := h
      funext i; simp only [Gate.applyNat, update]
      by_cases hit : i = t <;> by_cases hiq : i = q <;> simp_all
  | Gate.CX c t, f, v, h => by
      obtain ⟨hqc, hqt⟩ := h
      simp only [Gate.applyNat]
      rw [update_neq f q t v (Ne.symm hqt), update_neq f q c v (Ne.symm hqc)]
      exact update_comm f q t v (xor (f t) (f c)) hqt
  | Gate.CCX a b c, f, v, h => by
      obtain ⟨hqa, hqb, hqc⟩ := h
      simp only [Gate.applyNat]
      rw [update_neq f q c v (Ne.symm hqc), update_neq f q a v (Ne.symm hqa),
          update_neq f q b v (Ne.symm hqb)]
      exact update_comm f q c v (xor (f c) (f a && f b)) hqc
  | Gate.seq g₁ g₂, f, v, h => by
      simp only [Gate.applyNat, applyNat_update_avoids q g₁ f v h.1,
        applyNat_update_avoids q g₂ (Gate.applyNat g₁ f) v h.2]

/-- **Control an arbitrary `Gate` by one flag qubit** (`anc` is a shared scratch ancilla for the
    `CCX → C3X` lowering). -/
def controlGate (flag anc : Nat) : Gate → Gate
  | Gate.I => Gate.I
  | Gate.X t => Gate.CX flag t
  | Gate.CX c t => Gate.CCX flag c t
  | Gate.CCX a b t => Gate.seq (Gate.seq (Gate.CCX flag a anc) (Gate.CCX anc b t)) (Gate.CCX flag a anc)
  | Gate.seq g₁ g₂ => Gate.seq (controlGate flag anc g₁) (controlGate flag anc g₂)

/-- T-count of the control-lowered circuit: `X→CX` (0), `CX→CCX` (7), `CCX→3·CCX` (21). -/
def controlTcount : Gate → Nat
  | Gate.I => 0
  | Gate.X _ => 0
  | Gate.CX _ _ => 7
  | Gate.CCX _ _ _ => 21
  | Gate.seq g₁ g₂ => controlTcount g₁ + controlTcount g₂

/-- **CONTROL SEMANTICS .**  `controlGate flag anc g` acts as `g` when the flag is set and as the
    identity when it is clear, on any well-typed `g` disjoint from `flag`/`anc` with `anc` clean. -/
theorem controlGate_applyNat (dim flag anc : Nat) :
    ∀ (g : Gate), Gate.WellTyped dim g → Avoids flag g → Avoids anc g → anc ≠ flag →
      ∀ (f : Nat → Bool), f anc = false →
        Gate.applyNat (controlGate flag anc g) f = if f flag then Gate.applyNat g f else f
  | Gate.I, _, _, _, _, f, _ => by simp [controlGate]
  | Gate.X t, _, _, _, _, f, _ => by
      simp only [controlGate, Gate.applyNat]
      cases f flag
      · simp only [Bool.xor_false]; exact update_self f t
      · simp only [Bool.xor_true, if_true]
  | Gate.CX c t, _, _, _, _, f, _ => by
      simp only [controlGate, Gate.applyNat]
      cases f flag
      · simp only [Bool.false_and, Bool.xor_false]; exact update_self f t
      · simp only [Bool.true_and, if_true]
  | Gate.CCX a b t, hwt, hfa, haa, hne, f, hanc => by
      obtain ⟨_, _, _, hab, hat, hbt⟩ := hwt
      obtain ⟨hfla, hflb, hflt⟩ := hfa
      obtain ⟨hana, hanb, hant⟩ := haa
      simp only [controlGate, Gate.applyNat]
      cases hff : f flag
      · funext i
        simp only [update, hff, hanc, Bool.false_and, Bool.xor_false]
        by_cases hia : i = anc <;> by_cases hit : i = t <;> simp_all
      · funext i
        simp only [update, hff, hanc, Bool.true_and]
        by_cases hia : i = anc <;> by_cases hit : i = t <;>
          simp_all [Ne.symm]
  | Gate.seq g₁ g₂, hwt, hfa, haa, hne, f, hanc => by
      have hIH1 := controlGate_applyNat dim flag anc g₁ hwt.1 hfa.1 haa.1 hne f hanc
      have hflag1 : (Gate.applyNat g₁ f) flag = f flag := applyNat_avoids flag g₁ f hfa.1
      have hanc1 : (Gate.applyNat g₁ f) anc = false := by
        rw [applyNat_avoids anc g₁ f haa.1]; exact hanc
      have hIH2 := controlGate_applyNat dim flag anc g₂ hwt.2 hfa.2 haa.2 hne (Gate.applyNat g₁ f) hanc1
      have hIH2f := controlGate_applyNat dim flag anc g₂ hwt.2 hfa.2 haa.2 hne f hanc
      show Gate.applyNat (controlGate flag anc g₂) (Gate.applyNat (controlGate flag anc g₁) f)
        = if f flag then Gate.applyNat g₂ (Gate.applyNat g₁ f) else f
      by_cases hff : f flag
      · rw [hIH1, if_pos hff, hIH2, hflag1, if_pos hff, if_pos hff]
      · rw [hIH1, if_neg hff, hIH2f, if_neg hff, if_neg hff]

/-- **`controlGate` is well-typed** at the same `dim`. -/
theorem controlGate_wellTyped (dim flag anc : Nat) (hflag : flag < dim) (hanc : anc < dim) :
    ∀ (g : Gate), Gate.WellTyped dim g → Avoids flag g → Avoids anc g → anc ≠ flag →
      Gate.WellTyped dim (controlGate flag anc g)
  | Gate.I, _, _, _, _ => by simp only [controlGate, Gate.WellTyped]; omega
  | Gate.X t, hwt, hfa, _, _ => ⟨hflag, hwt, hfa⟩
  | Gate.CX c t, hwt, hfa, _, _ => ⟨hflag, hwt.1, hwt.2.1, hfa.1, hfa.2, hwt.2.2⟩
  | Gate.CCX a b t, hwt, hfa, haa, hne => by
      obtain ⟨ha, hb, ht, hab, hat, hbt⟩ := hwt
      obtain ⟨hfla, hflb, hflt⟩ := hfa
      obtain ⟨hana, hanb, hant⟩ := haa
      exact ⟨⟨⟨hflag, ha, hanc, hfla, hne.symm, hana.symm⟩,
              ⟨hanc, hb, ht, hanb, hant, hbt⟩⟩,
             ⟨hflag, ha, hanc, hfla, hne.symm, hana.symm⟩⟩
  | Gate.seq g₁ g₂, hwt, hfa, haa, hne =>
      ⟨controlGate_wellTyped dim flag anc hflag hanc g₁ hwt.1 hfa.1 haa.1 hne,
       controlGate_wellTyped dim flag anc hflag hanc g₂ hwt.2 hfa.2 haa.2 hne⟩

/-- **Exact T-count** of the control-lowered circuit. -/
theorem controlGate_tcount (flag anc : Nat) :
    ∀ (g : Gate), Gate.tcount (controlGate flag anc g) = controlTcount g
  | Gate.I => rfl
  | Gate.X _ => rfl
  | Gate.CX _ _ => rfl
  | Gate.CCX _ _ _ => rfl
  | Gate.seq g₁ g₂ => by
      simp only [controlGate, Gate.tcount, controlTcount,
        controlGate_tcount flag anc g₁, controlGate_tcount flag anc g₂]

/-! ## The coherent-control primitive passes the VERIFIER gate (axiom-clean). -/

#verify_clean wellTyped_avoids
#verify_clean applyNat_avoids
#verify_clean applyNat_update_avoids
#verify_clean controlGate_applyNat
#verify_clean controlGate_wellTyped
#verify_clean controlGate_tcount

end FormalRV.CFS
