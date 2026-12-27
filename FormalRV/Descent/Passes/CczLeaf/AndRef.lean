import FormalRV.Descent.Passes.Ground.GroundExec
import FormalRV.Descent.Passes.Ground.GroundSound

/-!
# The lowering relation of the AND form

`AndRef Cs Ci`: the command `Ci` is `Cs` with a measured reset of the target in front of some of
its Toffoli leaves (`BaseUCom.CCX a b t` becomes `resetAt dim t` then the Toffoli); everything else
is the same, constructor by constructor.  On an input whose target is `|0⟩` at each marked leaf
the reset is the identity, so `Ci` and `Cs` have the same channel there.

`AndL gs ae dim env off c Ci`: the source `c` executes to some `Cs` (`GAt`) and `AndRef Cs Ci`.
It is a lowering relation (`lowersAnd`), so the whole ground chain holds with it.  The leaves of a
record-parity body (`X`, `CX`, `CZ`) lower to unitaries that are not Toffolis, so `AndRef` leaves
them alone.

`andRef_first`: when the first gate of `c` is `CCX a b t`, the reset of `t` in front of that gate
is an AND refinement of `c`'s execution whose channel is the execution's after the reset; this is
how the run rule of S-AND (`runSound_and`) reads its template's ideal back on the source.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)
open FormalRV.QParamSpec.QParamSpec.Meaning (resetAt)

section AndRef

variable {dim : Nat}

/-- **The AND refinement of a command**: the same command, with the measured reset of the target
in front of some of its Toffoli leaves. -/
inductive AndRef : BaseCom dim → BaseCom dim → Prop
  | skip : AndRef Com.cskip Com.cskip
  | useq {A A' B B' : BaseCom dim} : AndRef A A' → AndRef B B' →
      AndRef (Com.useq A B) (Com.useq A' B')
  | meas (n : Nat) {A A' B B' : BaseCom dim} : AndRef A A' → AndRef B B' →
      AndRef (Com.meas n A B) (Com.meas n A' B')
  | leaf (u : BaseUCom dim) : AndRef (Com.embedU u) (Com.embedU u)
  | reset (a b t : Nat) : AndRef (Com.embedU (BaseUCom.CCX a b t))
      (Com.useq (resetAt dim t) (Com.embedU (BaseUCom.CCX a b t)))

theorem AndRef.refl : ∀ C : BaseCom dim, AndRef C C
  | .cskip => .skip
  | .useq a b => .useq (AndRef.refl a) (AndRef.refl b)
  | .embedU u => .leaf u
  | .meas n a b => .meas n (AndRef.refl a) (AndRef.refl b)

theorem X_ne_CCX (q a b t : Nat) : (BaseUCom.X q : BaseUCom dim) ≠ BaseUCom.CCX a b t := by
  simp [BaseUCom.X, BaseUCom.CCX]

theorem H_ne_CCX (q a b t : Nat) : (BaseUCom.H q : BaseUCom dim) ≠ BaseUCom.CCX a b t := by
  simp [BaseUCom.H, BaseUCom.CCX]

theorem CNOT_ne_CCX (u v a b t : Nat) :
    (BaseUCom.CNOT u v : BaseUCom dim) ≠ BaseUCom.CCX a b t := by
  simp [BaseUCom.CNOT, BaseUCom.CCX]

theorem Rz_ne_CCX (θ : ℝ) (q a b t : Nat) :
    (BaseUCom.Rz θ q : BaseUCom dim) ≠ BaseUCom.CCX a b t := by
  simp [BaseUCom.Rz, BaseUCom.CCX]

theorem controlled_Rz_ne_CCX (u v : Nat) (θ : ℝ) (a b t : Nat) :
    (BaseUCom.controlled_Rz u v θ : BaseUCom dim) ≠ BaseUCom.CCX a b t := by
  simp [BaseUCom.controlled_Rz, BaseUCom.CCX, BaseUCom.Rz, BaseUCom.H]

/-- A Toffoli determines its target. -/
theorem CCX_target_inj {a b t a' b' t' : Nat}
    (h : (BaseUCom.CCX a b t : BaseUCom dim) = BaseUCom.CCX a' b' t') : t = t' := by
  simp only [BaseUCom.CCX, BaseUCom.H, UCom.seq.injEq, UCom.app1.injEq] at h
  exact h.1.1.2

/-- A unitary leaf that is not a Toffoli has itself as its only and refinement. -/
theorem AndRef.embedU_eq {u : BaseUCom dim} (hu : ∀ a b t, u ≠ BaseUCom.CCX a b t)
    {C : BaseCom dim} (h : AndRef (Com.embedU u) C) : C = Com.embedU u := by
  cases h with
  | leaf => rfl
  | reset a b t => exact absurd rfl (hu a b t)

theorem AndRef.foldl (X Y : Nat → BaseCom dim) : ∀ (ks : List Nat) (S S' : BaseCom dim),
    AndRef S S' → (∀ k ∈ ks, AndRef (Y k) (X k)) →
      AndRef (ks.foldl (fun acc k ↦ Com.useq acc (Y k)) S)
        (ks.foldl (fun acc k ↦ Com.useq acc (X k)) S')
  | [], _, _, h, _ => h
  | k :: ks, _, _, h, hk =>
      AndRef.foldl X Y ks _ _ (.useq h (hk k (by simp))) (fun j hj ↦ hk j (by simp [hj]))

theorem AndRef.foldr (X Y : Nat → BaseCom dim) : ∀ (ks : List Nat),
    (∀ k ∈ ks, AndRef (Y k) (X k)) →
      AndRef (ks.foldr (fun k acc ↦ Com.useq (Y k) acc) Com.cskip)
        (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
  | [], _ => .skip
  | k :: ks, hk => .useq (hk k (by simp)) (AndRef.foldr X Y ks (fun j hj ↦ hk j (by simp [hj])))

/-- Two commands whose and refinements correspond, up to `Related`, in both directions. -/
def AndRR (A B : BaseCom dim) : Prop :=
  (∀ Ai, AndRef A Ai → ∃ Bi, AndRef B Bi ∧ Related Ai Bi) ∧
    (∀ Bi, AndRef B Bi → ∃ Ai, AndRef A Ai ∧ Related Bi Ai)

/-- The correspondence is preserved by the source regroupings `SrcEquiv` relates. -/
theorem andRR_congr : SeqCongr (AndRR (dim := dim)) where
  refl A := ⟨fun Ai h ↦ ⟨Ai, h, Related.refl _⟩, fun Ai h ↦ ⟨Ai, h, Related.refl _⟩⟩
  symm h := ⟨h.2, h.1⟩
  trans h1 h2 :=
    ⟨fun Ai h ↦ let ⟨Bi, hB, r1⟩ := h1.1 Ai h; let ⟨Ci, hC, r2⟩ := h2.1 Bi hB
      ⟨Ci, hC, rel_trans r1 r2⟩,
     fun Ci h ↦ let ⟨Bi, hB, r1⟩ := h2.2 Ci h; let ⟨Ai, hA, r2⟩ := h1.2 Bi hB
      ⟨Ai, hA, rel_trans r1 r2⟩⟩
  seq h1 h2 := by
    constructor
    · intro Xi h
      cases h with
      | useq ha hb =>
        obtain ⟨A', hA', r1⟩ := h1.1 _ ha
        obtain ⟨B', hB', r2⟩ := h2.1 _ hb
        exact ⟨_, .useq hA' hB', rel_seq r1 r2⟩
    · intro Xi h
      cases h with
      | useq ha hb =>
        obtain ⟨A', hA', r1⟩ := h1.2 _ ha
        obtain ⟨B', hB', r2⟩ := h2.2 _ hb
        exact ⟨_, .useq hA' hB', rel_seq r1 r2⟩
  assoc A B C := by
    constructor
    · intro Xi h
      cases h with
      | useq hab hc =>
        cases hab with
        | useq ha hb => exact ⟨_, .useq ha (.useq hb hc), rel_assoc _ _ _⟩
    · intro Xi h
      cases h with
      | useq ha hbc =>
        cases hbc with
        | useq hb hc => exact ⟨_, .useq (.useq ha hb) hc, rel_symm (rel_assoc _ _ _)⟩
  skipL A := by
    constructor
    · intro Xi h
      cases h with
      | useq hs ha =>
        cases hs
        exact ⟨_, ha, rel_skipL _⟩
    · intro Ai h
      exact ⟨_, .useq .skip h, rel_symm (rel_skipL _)⟩
  skipR A := by
    constructor
    · intro Xi h
      cases h with
      | useq ha hs =>
        cases hs
        exact ⟨_, ha, rel_skipR _⟩
    · intro Ai h
      exact ⟨_, .useq h .skip, rel_symm (rel_skipR _)⟩
  meas n _ _ h := by
    constructor
    · intro Xi hx
      cases hx with
      | meas _ ha hs =>
        cases hs
        obtain ⟨A', hA', r⟩ := h.1 _ ha
        exact ⟨_, .meas n hA' .skip, rel_meas n r⟩
    · intro Xi hx
      cases hx with
      | meas _ ha hs =>
        cases hs
        obtain ⟨A', hA', r⟩ := h.2 _ ha
        exact ⟨_, .meas n hA' .skip, rel_meas n r⟩

end AndRef

/-- **The lowering relation of the AND form**: the source executes to `Cs`, and `Ci` is an AND
refinement of `Cs`. -/
def AndL (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (c : Circ)
    (Ci : BaseCom dim) : Prop :=
  ∃ Cs, GAt gs ae dim env off c Cs ∧ AndRef Cs Ci

section Lowers

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- The executions of the trips of a loop, chosen once. -/
theorem andL_trips {off : Nat} {b : Circ} {n : Nat} (envOf : Nat → VarEnv)
    (X : Nat → BaseCom dim) (h : ∀ k < n, AndL gs ae dim (envOf k) off b (X k)) :
    ∃ Y : Nat → BaseCom dim, ∀ k < n, GAt gs ae dim (envOf k) off b (Y k) ∧ AndRef (Y k) (X k) := by
  haveI : Inhabited (BaseCom dim) := ⟨Com.cskip⟩
  exact choose_fn (P := fun k Y ↦ GAt gs ae dim (envOf k) off b Y ∧ AndRef Y (X k)) h

/-- The three leaves of a record-parity body lower to unitaries that are not Toffolis. -/
theorem andRef_X {env : VarEnv} {off : Nat} {q : GExpr} {C C' : BaseCom dim}
    (h : GAt gs ae dim env off (.X q) C) (r : AndRef C C') : C' = C := by
  rw [GAt.X_inv h] at r ⊢
  exact AndRef.embedU_eq (X_ne_CCX _) r

theorem andRef_CX {env : VarEnv} {off : Nat} {a t : GExpr} {C C' : BaseCom dim}
    (h : GAt gs ae dim env off (.CX a t) C) (r : AndRef C C') : C' = C := by
  rw [GAt.CX_inv h] at r ⊢
  exact AndRef.embedU_eq (CNOT_ne_CCX _ _) r

theorem andRef_cRz {env : VarEnv} {off : Nat} {a t : GExpr} {C C' : BaseCom dim}
    (h : GAt gs ae dim env off (.ctrl a (.Rz t (.lit 0))) C) (r : AndRef C C') : C' = C := by
  rw [GAt.cRz_inv h] at r ⊢
  exact AndRef.embedU_eq (controlled_Rz_ne_CCX _ _ _) r

/-- **The AND form's relation is a lowering relation.** -/
instance lowersAnd (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) :
    Lowers gs ae dim (AndL gs ae dim) where
  of_gat h := ⟨_, h, AndRef.refl _⟩
  seq := fun ⟨_, ha, ra⟩ ⟨_, hb, rb⟩ ↦ ⟨_, ha.seq hb, .useq ra rb⟩
  embed := fun ⟨_, h, r⟩ ↦ ⟨_, GAt.embed_iff.mpr h, r⟩
  ite := fun ⟨_, h, r⟩ ↦ ⟨_, GAt.ite_iff.mpr h, r⟩
  cif := fun ⟨_, h, r⟩ ↦ ⟨_, GAt.cif_iff.mpr ⟨_, h, rfl⟩, .meas _ r .skip⟩
  forRange X h := by
    obtain ⟨Y, hY⟩ := andL_trips _ X h
    exact ⟨_, GAt.forRange_iff.mpr ⟨Y, fun k hk ↦ (hY k hk).1, rfl⟩,
      AndRef.foldl X Y _ _ _ .skip (fun k hk ↦ (hY k (List.mem_range.mp hk)).2)⟩
  forRangeH X h := by
    obtain ⟨Y, hY⟩ := andL_trips _ X h
    exact ⟨_, GAt.forRangeH_iff.mpr ⟨Y, fun k hk ↦ (hY k hk).1, rfl⟩,
      AndRef.foldr X Y _ (fun k hk ↦ (hY k (List.mem_range.mp hk)).2)⟩
  forRangeDown X h := by
    obtain ⟨Y, hY⟩ := andL_trips _ X h
    exact ⟨_, GAt.forRangeDown_iff.mpr ⟨Y, fun k hk ↦ (hY k hk).1, rfl⟩,
      AndRef.foldl X Y _ _ _ .skip (fun k hk ↦ (hY k (by simpa using! hk)).2)⟩
  congr hx env off C := fun ⟨Cs, h, r⟩ ↦ by
    obtain ⟨Cs', h', rr⟩ := (hx.sound_of andRR_congr).1 env off Cs h
    obtain ⟨C', r', rel⟩ := rr.1 C r
    exact ⟨C', ⟨Cs', h', r'⟩, rel⟩
  call hgs _ _ _ hd hr env off C := fun ⟨Cs, h, r⟩ ↦
    ⟨Cs, (GAt.call_iff gs ae dim hgs hd hr env off Cs).mpr h, r⟩
  leaf_X := fun ⟨_, h, r⟩ ↦ by rw [andRef_X h r]; exact h
  leaf_CX := fun ⟨_, h, r⟩ ↦ by rw [andRef_CX h r]; exact h
  leaf_cRz := fun ⟨_, h, r⟩ ↦ by rw [andRef_cRz h r]; exact h

/-- **The reset before the first gate.**  If the first gate of `c` is `CCX a b t` and `c` executes
to `Cs`, then putting the measured reset of the target in front of that gate gives an AND
refinement of `Cs` whose channel is `Cs`'s after the reset. -/
theorem andRef_first {env : VarEnv} {off : Nat} {a b t : GExpr} (c : Circ) {Cs : BaseCom dim}
    (hf : firstGate c = .CCX a b t) (hg : GAt gs ae dim env off c Cs) :
    ∃ Ci, AndRef Cs Ci ∧
      ∀ ρ, c_eval Ci ρ = c_eval Cs (c_eval (resetAt dim (off + t.eval env ae)) ρ) := by
  induction c generalizing Cs with
  | seq c₁ c₂ ih₁ _ =>
    obtain ⟨A, B, hA, _, rfl⟩ := GAt.seq_inv hg
    obtain ⟨Ai, hr, he⟩ := ih₁ hf hA
    exact ⟨Com.useq Ai B, .useq hr (AndRef.refl B), fun ρ ↦ by simp [he]⟩
  | CCX a' b' t' =>
    simp only [firstGate, Circ.CCX.injEq] at hf
    obtain ⟨rfl, rfl, rfl⟩ := hf
    rw [GAt.CCX_inv hg]
    exact ⟨_, .reset _ _ _, fun ρ ↦ by simp⟩
  | _ => simp [firstGate] at hf

end Lowers

#verify_clean andRR_congr
#verify_clean lowersAnd
#verify_clean andRef_first

end FormalRV.Descent.Passes
