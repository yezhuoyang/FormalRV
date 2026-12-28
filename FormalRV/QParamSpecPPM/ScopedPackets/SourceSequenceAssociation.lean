import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramComposition

/-!
# Source sequence association with fuel checks

This module reassociates source sequences with explicit elaboration-fuel checks; only sequence nodes
are rearranged. The certificate `Shape` is syntactic data (`atoms`, `Shape.atoms_eq`), and its
checker `Shape.check` supplies every fuel-stability premise from `groundAfter`, including inside
gadget environments. `Shape.sound` and `packet` are the soundness results, with `Related` the
channel relation.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SourceSequenceAssociation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam FormalRV.QParamSpecPPM.SourceExecution
open FormalRV.QParamSpecPPM.Junk

theorem seq_inv {gs : GadgetEnv} {f : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {off : Nat} {a b : Circ} {C : BaseCom dim}
    (h : At gs (f+1) ae dim env off (.seq a b) C) :
    ∃ A B, At gs f ae dim env off a A ∧ At gs f ae dim env off b B ∧ C = Com.useq A B := by
  have h0 := h []
  rw [elab_seq] at h0
  cases ha : (elabAt gs ae f env a).toBaseCom ae dim [] off with
  | none => simp [Circ.toBaseCom, ha] at h0
  | some A =>
    cases hb : (elabAt gs ae f env b).toBaseCom ae dim [] off with
    | none => simp [Circ.toBaseCom, ha, hb] at h0
    | some B =>
      simp only [Circ.toBaseCom, ha, hb, Option.some.injEq] at h0
      subst C
      have hr (reader : VarEnv) :
          (elabAt gs ae f env a).toBaseCom ae dim reader off = some A ∧
          (elabAt gs ae f env b).toBaseCom ae dim reader off = some B := by
        have hh := h reader
        rw [elab_seq] at hh
        cases ea : (elabAt gs ae f env a).toBaseCom ae dim reader off <;>
          cases eb : (elabAt gs ae f env b).toBaseCom ae dim reader off <;>
          simp_all [Circ.toBaseCom]
      exact ⟨A, B, fun r ↦ (hr r).1, fun r ↦ (hr r).2, rfl⟩

theorem fuel_eq {gs : GadgetEnv} {f g : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {off : Nat} {c : Circ} {C : BaseCom dim}
    (hg : groundAfter gs f c = true) (hfg : f ≤ g) :
    At gs f ae dim env off c C ↔ At gs g ae dim env off c C := by
  unfold At
  rw [elab_ge_of_groundAfter gs ae f env c hg hfg]

inductive Shape : Circ → Circ → Type where
  | refl (c : Circ) : Shape c c
  | seq {a b x y : Circ} : Shape a x → Shape b y → Shape (.seq a b) (.seq x y)
  | assoc (a b c : Circ) : Shape (.seq (.seq a b) c) (.seq a (.seq b c))
  | unassoc (a b c : Circ) : Shape (.seq a (.seq b c)) (.seq (.seq a b) c)
  | trans {a b c : Circ} : Shape a b → Shape b c → Shape a c

/-- Barriers are kept as whole syntax nodes, including their binders and call arguments. -/
def atoms : Circ → List Circ
  | .seq a b => atoms a ++ atoms b
  | c => [c]

theorem Shape.atoms_eq {a b : Circ} (s : Shape a b) : atoms a = atoms b := by
  induction s with
  | refl => rfl
  | seq _ _ ihx ihy => simp only [atoms, ihx, ihy]
  | assoc => simp only [atoms, List.append_assoc]
  | unassoc => simp only [atoms, List.append_assoc]
  | trans _ _ ihx ihy => exact ihx.trans ihy

def Shape.check {a b : Circ} (gs : GadgetEnv) (fuel : Nat) : Shape a b → Bool
  | .refl _ => true
  | .seq x y => match fuel with
      | 0 => false
      | f+1 => x.check gs f && y.check gs f
  | .assoc a _ c | .unassoc a _ c => match fuel with
      | 0 | 1 => false
      | f+2 => groundAfter gs f a && groundAfter gs f c
  | .trans x y => x.check gs fuel && y.check gs fuel

def Related {dim : Nat} (A B : BaseCom dim) : Prop :=
  (∀ ρ, c_eval A ρ = c_eval B ρ) ∧ (∀ w, ComFresh w A ↔ ComFresh w B)

theorem Related.refl {dim : Nat} (A : BaseCom dim) : Related A A :=
  ⟨fun _ ↦ rfl, fun _ ↦ Iff.rfl⟩

theorem Related.seq {dim : Nat} {A B X Y : BaseCom dim}
    (ha : Related A X) (hb : Related B Y) : Related (Com.useq A B) (Com.useq X Y) :=
  ⟨fun ρ ↦ by simp only [c_eval_useq, ha.1, hb.1],
    fun w ↦ and_congr (ha.2 w) (hb.2 w)⟩

theorem Shape.sound {a b : Circ} (s : Shape a b) (gs : GadgetEnv) (f : Nat)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (hc : s.check gs f = true) {A : BaseCom dim} (ha : At gs f ae dim env off a A) :
    ∃ B, At gs f ae dim env off b B ∧ Related A B := by
  induction s generalizing f A with
  | refl a => exact ⟨A, ha, Related.refl A⟩
  | seq x y ihx ihy =>
    cases f with
    | zero => simp [Shape.check] at hc
    | succ f =>
      simp only [Shape.check, Bool.and_eq_true] at hc
      obtain ⟨X, Y, hx, hy, rfl⟩ := seq_inv ha
      obtain ⟨U, hu, heu⟩ := ihx f hc.1 hx
      obtain ⟨V, hv, hev⟩ := ihy f hc.2 hy
      exact ⟨_, hu.seq hv, heu.seq hev⟩
  | assoc a b c =>
    cases f with
    | zero => simp [Shape.check] at hc
    | succ f =>
      cases f with
      | zero => simp [Shape.check] at hc
      | succ f =>
        simp only [Shape.check, Bool.and_eq_true] at hc
        obtain ⟨AB, C, hab, hc', rfl⟩ := seq_inv ha
        obtain ⟨A, B, ha', hb, rfl⟩ := seq_inv hab
        have hA := (fuel_eq hc.1 (Nat.le_succ f)).mp ha'
        have hC := (fuel_eq hc.2 (Nat.le_succ f)).mpr hc'
        exact ⟨_, hA.seq (hb.seq hC), fun _ ↦ rfl, fun _ ↦ and_assoc⟩
  | unassoc a b c =>
    cases f with
    | zero => simp [Shape.check] at hc
    | succ f =>
      cases f with
      | zero => simp [Shape.check] at hc
      | succ f =>
        simp only [Shape.check, Bool.and_eq_true] at hc
        obtain ⟨A, BC, ha', hbc, rfl⟩ := seq_inv ha
        obtain ⟨B, C, hb, hc', rfl⟩ := seq_inv hbc
        have hA := (fuel_eq hc.1 (Nat.le_succ f)).mpr ha'
        have hC := (fuel_eq hc.2 (Nat.le_succ f)).mp hc'
        exact ⟨_, (hA.seq hb).seq hC, fun _ ↦ rfl, fun _ ↦ and_assoc.symm⟩
  | trans x y ihx ihy =>
    simp only [Shape.check, Bool.and_eq_true] at hc
    obtain ⟨B, hb, he⟩ := ihx f hc.1 ha
    obtain ⟨C, hc', he'⟩ := ihy f hc.2 hb
    exact ⟨C, hc', fun ρ ↦ (he.1 ρ).trans (he'.1 ρ),
      fun w ↦ (he.2 w).trans (he'.2 w)⟩

theorem packet {gs : GadgetEnv} {sf tf : Nat}
    {cfg : ContextualAllocation.Placement} {s0 s1 : ContextualAllocation.Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M lo hi : Nat}
    {a b : Circ} {out : FormalRV.QParamPPM.QParamPPMAST} {P A : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (shape : Shape a b) (hc : shape.check gs sf = true)
    (hg : groundAfter gs tf a = true) (hf : tf ≤ sf)
    (h : ScopedProgramComposition.Packet gs tf cfg s0 s1 ae dim env off D M lo hi
      a out P A J ε K L B) :
    ∃ C, ScopedProgramComposition.Packet gs sf cfg s0 s1 ae dim env off D M lo hi
      b out P C J ε K L B := by
  obtain ⟨C, hs, he⟩ := shape.sound gs sf ae dim env off hc ((fuel_eq hg hf).mp h.source)
  refine ⟨C, hs, h.allocated, { h.region with
    lowering := ?_
    source_fresh := fun w hw ↦ (he.2 w).mp (h.region.source_fresh w hw)
    ideal_lipschitz := ?_ }⟩
  · intro ρ hρ
    rw [← he.1]
    exact h.region.lowering ρ hρ
  · intro σ τ
    rw [← he.1, ← he.1]
    exact h.region.ideal_lipschitz σ τ

#verify_clean seq_inv
#verify_clean fuel_eq
#verify_clean Shape.atoms_eq
#verify_clean Shape.sound
#verify_clean packet

end FormalRV.QParamSpecPPM.SourceSequenceAssociation
