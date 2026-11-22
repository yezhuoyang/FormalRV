import FormalRV.Descent.Passes.CczLeaf.AndElim

/-!
# The clean-target premise on the source

`ZeroJ gs ae dim env off Z c Z'`: at the parameter point `env` and offset `off`, started on a state
whose wires `Z` (absolute) are `|0⟩`, every Toffoli of `c` finds its target in the current set of
`|0⟩` wires, and the wires `Z'` are `|0⟩` at the end.  The leaves keep the wires they do not touch
(a Toffoli also needs its target in the set); a sequence threads the set; a classical branch runs
its body from a subset that avoids the record it reads; a loop keeps an invariant set; a call with
the identity placement is judged on the callee's body at its arguments; `weaken` shrinks the end
set and grows the start set.  A source with a `cifPar`, a general `ctrl`, a `prim` or a call placed
by a map has no derivation.

`ZeroJ.sound`: every execution of a judged source is a `CleanTriple`, so its Toffoli targets are
clean on every set of inputs whose start wires are `|0⟩` (`ZeroJ.ccxClean`), which is the premise
`andRef_elim` and `endpoint_spec_and` ask for.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpecPPM.Junk (CleanOn)

/-- **The clean-target judgment on the source.** -/
inductive ZeroJ (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) :
    VarEnv → Nat → List Nat → Circ → List Nat → Prop
  | skip {env : VarEnv} {off : Nat} {Z Z' : List Nat} :
      (∀ w ∈ Z', w ∈ Z) → ZeroJ gs ae dim env off Z .skip Z'
  | X {env : VarEnv} {off : Nat} {Z Z' : List Nat} {q : GExpr} :
      (∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ w ≠ off + q.eval env ae) →
      ZeroJ gs ae dim env off Z (.X q) Z'
  | CX {env : VarEnv} {off : Nat} {Z Z' : List Nat} {a t : GExpr} :
      (∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ w ≠ off + a.eval env ae ∧ w ≠ off + t.eval env ae) →
      ZeroJ gs ae dim env off Z (.CX a t) Z'
  | CCX {env : VarEnv} {off : Nat} {Z Z' : List Nat} {a b t : GExpr} :
      off + t.eval env ae ∈ Z →
      (∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ w ≠ off + a.eval env ae ∧ w ≠ off + b.eval env ae ∧
        w ≠ off + t.eval env ae) →
      ZeroJ gs ae dim env off Z (.CCX a b t) Z'
  | H {env : VarEnv} {off : Nat} {Z Z' : List Nat} {q : GExpr} :
      (∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ w ≠ off + q.eval env ae) →
      ZeroJ gs ae dim env off Z (.H q) Z'
  | Rz {env : VarEnv} {off : Nat} {Z Z' : List Nat} {q k : GExpr} :
      (∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ w ≠ off + q.eval env ae) →
      ZeroJ gs ae dim env off Z (.Rz q k) Z'
  | cRz {env : VarEnv} {off : Nat} {Z Z' : List Nat} {a t k : GExpr} :
      (∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ w ≠ off + a.eval env ae ∧ w ≠ off + t.eval env ae) →
      ZeroJ gs ae dim env off Z (.ctrl a (.Rz t k)) Z'
  | measure {env : VarEnv} {off : Nat} {Z Z' : List Nat} {q k : GExpr} :
      (∀ w ∈ Z', w ∈ Z ∧ w < dim ∧ w ≠ off + q.eval env ae ∧ w ≠ k.eval env ae) →
      ZeroJ gs ae dim env off Z (.measure q k) Z'
  | seq {env : VarEnv} {off : Nat} {Z Z₁ Z' : List Nat} {a b : Circ} :
      ZeroJ gs ae dim env off Z a Z₁ → ZeroJ gs ae dim env off Z₁ b Z' →
      ZeroJ gs ae dim env off Z (.seq a b) Z'
  | cif {env : VarEnv} {off : Nat} {Z Zb Z' : List Nat} {k : GExpr} {b : Circ} :
      (∀ w ∈ Zb, w ∈ Z ∧ w ≠ k.eval env ae) → ZeroJ gs ae dim env off Zb b Z' →
      (∀ w ∈ Z', w ∈ Zb) → ZeroJ gs ae dim env off Z (.cif k b) Z'
  | embed {env : VarEnv} {off : Nat} {Z Z' : List Nat} {o : GExpr} {b : Circ} :
      ZeroJ gs ae dim env (off + o.eval env ae) Z b Z' → ZeroJ gs ae dim env off Z (.embed o b) Z'
  | ite {env : VarEnv} {off : Nat} {Z Z' : List Nat} {p : GPred} {a b : Circ} :
      ZeroJ gs ae dim env off Z (if p.eval env ae then a else b) Z' →
      ZeroJ gs ae dim env off Z (.ite p a b) Z'
  | forRange {env : VarEnv} {off : Nat} {Z : List Nat} {v : String} {lo hi : GExpr} {b : Circ} :
      (∀ k < hi.eval env ae - lo.eval env ae,
        ZeroJ gs ae dim ((v, lo.eval env ae + k) :: env) off Z b Z) →
      ZeroJ gs ae dim env off Z (.forRange v lo hi b) Z
  | forRangeH {env : VarEnv} {off : Nat} {Z : List Nat} {v : String} {lo hi : GExpr} {b : Circ} :
      (∀ k < hi.eval env ae - lo.eval env ae,
        ZeroJ gs ae dim ((v, lo.eval env ae + k) :: env) off Z b Z) →
      ZeroJ gs ae dim env off Z (.forRangeH v lo hi b) Z
  | forRangeDown {env : VarEnv} {off : Nat} {Z : List Nat} {v : String} {hi : GExpr} {b : Circ} :
      (∀ k < hi.eval env ae, ZeroJ gs ae dim ((v, k) :: env) off Z b Z) →
      ZeroJ gs ae dim env off Z (.forRangeDown v hi b) Z
  | call {env : VarEnv} {off : Nat} {Z Z' : List Nat} {n : String} {args : List GExpr}
      {d : GadgetDef} : gs.find n = some d → isRev n = false →
      ZeroJ gs ae dim (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) off Z d.body Z' →
      ZeroJ gs ae dim env off Z (.call n args MapExpr.idM) Z'
  | weaken {env : VarEnv} {off : Nat} {Z Z₀ Z' Z₁ : List Nat} {c : Circ} :
      ZeroJ gs ae dim env off Z c Z' → (∀ w ∈ Z, w ∈ Z₀) → (∀ w ∈ Z₁, w ∈ Z') →
      ZeroJ gs ae dim env off Z₀ c Z₁

section Sound

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- **The judgment is sound**: every execution of a judged source is a clean-target triple. -/
theorem ZeroJ.sound (hgs : GadgetsOK gs) {env : VarEnv} {off : Nat} {Z Z' : List Nat} {c : Circ}
    (h : ZeroJ gs ae dim env off Z c Z') :
    ∀ {Cs : BaseCom dim}, GAt gs ae dim env off c Cs → CleanTriple Z Cs Z' := by
  induction h with
  | skip hk =>
    intro Cs hg
    rw [GAt.skip_inv hg]
    exact CleanTriple.skip hk
  | X hk =>
    intro Cs hg
    rw [GAt.X_inv hg]
    exact CleanTriple.unitary (X_ne_CCX _) (fun w hw ↦ ⟨(hk w hw).1, (hk w hw).2.1, (hk w hw).2.2⟩)
  | CX hk =>
    intro Cs hg
    rw [GAt.CX_inv hg]
    exact CleanTriple.cnot hk
  | CCX ht hk =>
    intro Cs hg
    rw [GAt.CCX_inv hg]
    exact CleanTriple.ccx ht hk
  | H hk =>
    intro Cs hg
    rw [GAt.H_inv hg]
    exact CleanTriple.unitary (H_ne_CCX _) (fun w hw ↦ ⟨(hk w hw).1, (hk w hw).2.1, (hk w hw).2.2⟩)
  | Rz hk =>
    intro Cs hg
    rw [GAt.Rz_inv hg]
    exact CleanTriple.unitary (Rz_ne_CCX _ _)
      (fun w hw ↦ ⟨(hk w hw).1, (hk w hw).2.1, (hk w hw).2.2⟩)
  | cRz hk =>
    intro Cs hg
    rw [GAt.cRz_inv hg]
    refine CleanTriple.unitary (controlled_Rz_ne_CCX _ _ _)
      (fun w hw ↦ ⟨(hk w hw).1, (hk w hw).2.1, ?_⟩)
    have h1 := (hk w hw).2.2.1
    have h2 := (hk w hw).2.2.2
    simp only [BaseUCom.controlled_Rz, BaseUCom.is_fresh, BaseUCom.Rz, BaseUCom.CNOT]
    exact ⟨h1, ⟨h1, h2⟩, h2, ⟨h1, h2⟩, h2⟩
  | measure hk =>
    intro Cs hg
    rw [GAt.measure_inv hg]
    exact CleanTriple.meas (Zb := _) (fun w hw ↦ ⟨(hk w hw).1, (hk w hw).2.2.1⟩)
      (CleanTriple.unitary (X_ne_CCX _) (fun w hw ↦ ⟨hw, (hk w hw).2.1, (hk w hw).2.2.2⟩))
      (CleanTriple.skip (fun _ h ↦ h))
  | seq _ _ iha ihb =>
    intro Cs hg
    obtain ⟨A, B, hA, hB, rfl⟩ := GAt.seq_inv hg
    exact (iha hA).useq (ihb hB)
  | cif hb _ hk ih =>
    intro Cs hg
    obtain ⟨B, hB, rfl⟩ := GAt.cif_iff.mp hg
    exact CleanTriple.meas hb (ih hB) (CleanTriple.skip hk)
  | embed _ ih =>
    intro Cs hg
    exact ih (GAt.embed_iff.mp hg)
  | ite _ ih =>
    intro Cs hg
    exact ih (GAt.ite_iff.mp hg)
  | forRange _ ih =>
    intro Cs hg
    obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp hg
    exact CleanTriple.foldl X _ _ (CleanTriple.skip (fun _ h ↦ h))
      (fun k hk ↦ ih k (List.mem_range.mp hk) (hX k (List.mem_range.mp hk)))
  | forRangeH _ ih =>
    intro Cs hg
    obtain ⟨X, hX, rfl⟩ := GAt.forRangeH_iff.mp hg
    exact CleanTriple.foldr X _
      (fun k hk ↦ ih k (List.mem_range.mp hk) (hX k (List.mem_range.mp hk)))
  | forRangeDown _ ih =>
    intro Cs hg
    obtain ⟨X, hX, rfl⟩ := GAt.forRangeDown_iff.mp hg
    exact CleanTriple.foldl X _ _ (CleanTriple.skip (fun _ h ↦ h))
      (fun k hk ↦ ih k (by simpa using hk) (hX k (by simpa using hk)))
  | call hd hr _ ih =>
    intro Cs hg
    exact ih ((GAt.call_iff gs ae dim hgs hd hr _ _ Cs).mp hg)
  | weaken _ h₀ h₁ ih =>
    intro Cs hg
    exact (ih hg).weaken h₀ h₁

/-- **The premise from the judgment**: a judged source's executions have clean Toffoli targets on
every set of inputs whose start wires are `|0⟩`. -/
theorem ZeroJ.ccxClean (hgs : GadgetsOK gs) {env : VarEnv} {off : Nat} {Z Z' : List Nat}
    {c : Circ} (h : ZeroJ gs ae dim env off Z c Z') {Cs : BaseCom dim}
    (hg : GAt gs ae dim env off c Cs) {S : DensityMat dim → Prop}
    (hS : ∀ ρ, S ρ → CleanOn dim Z ρ) : CcxClean S Cs :=
  (h.sound hgs hg).ccxClean hS

end Sound

#verify_clean ZeroJ.sound
#verify_clean ZeroJ.ccxClean

end FormalRV.Descent.Passes
