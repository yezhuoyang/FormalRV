import FormalRV.QParamSpecPPM.Certificates.PendingApproximation

/-!
# Encapsulating a source run from local gate dictionaries

This proof tree contains only local gate identities and sequence nodes. Its source denotation,
rotation-list identity, and actual `Circ.toPPMPending` output are theorems proved by induction.
It is not an alternative compiler. In particular, adjacent gates are kept in one pending run
across arbitrary source `seq` nesting, exactly as in the production compiler.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RunDictionary

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.PendingApproximation

/-- Gate-by-gate evidence for a straight-line source run. A leaf carries one dictionary law;
the sequence constructor carries no parent denotation or semantic-correctness assumption. -/
inductive Certificate (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    Circ → List RotSym → PauliAlgebra.DistinctWires → BaseCom dim → Prop where
  | leaf (c : Circ) (rs : List RotSym) (Cs : BaseCom dim)
      (hrun : Circ.runRots c = some rs)
      (hsource : c.toBaseCom aenv dim env off = some Cs)
      (hdict : ∀ ρ, idealRotations dim env aenv off rs ρ = c_eval Cs ρ) :
      Certificate dim env aenv off c rs (Circ.runDistinct c) Cs
  | seq {a b : Circ} {ra rb : List RotSym} {da db : PauliAlgebra.DistinctWires}
      {Ca Cb : BaseCom dim}
      (ha : Certificate dim env aenv off a ra da Ca)
      (hb : Certificate dim env aenv off b rb db Cb) :
      Certificate dim env aenv off (.seq a b) (ra ++ rb) (da ++ db) (Com.useq Ca Cb)

namespace Certificate

variable {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat}
variable {c : Circ} {rs : List RotSym} {ds : PauliAlgebra.DistinctWires} {Cs : BaseCom dim}

/-- Successful source denotation follows from the local leaf pins. -/
theorem source_denote (h : Certificate dim env aenv off c rs ds Cs) :
    c.toBaseCom aenv dim env off = some Cs := by
  induction h with
  | leaf _ _ _ _ hs _ => exact hs
  | seq _ _ iha ihb => simp only [Circ.toBaseCom, iha, ihb]

/-- Local dictionary identities encapsulate to the entire run on arbitrary full inputs. -/
theorem ideal_eq (h : Certificate dim env aenv off c rs ds Cs) (ρ : DensityMat dim) :
    idealRotations dim env aenv off rs ρ = c_eval Cs ρ := by
  induction h generalizing ρ with
  | leaf _ _ _ _ _ hd => exact hd ρ
  | seq _ _ iha ihb =>
      rw [idealRotations_append, iha, ihb]
      rfl

/-- The actual compiler accumulates any admitted run leaf; the skip case is normalized. -/
theorem compile_leaf (p : PendingRun) (c : Circ) (rs : List RotSym)
    (h : Circ.runRots c = some rs) :
    Circ.toPPMPending p c = some (.nop,
      ⟨p.rots ++ rs, p.distinct ++ Circ.runDistinct c, p.ancNext⟩) := by
  cases c with
  | skip =>
      simp only [Circ.runRots, Option.some.injEq] at h
      subst rs
      cases p
      simp [Circ.toPPMPending, Circ.runDistinct]
  | X q | CX a b | CCX a b c | H q | Rz q k =>
      simp only [Circ.runRots, Option.some.injEq] at h
      subst rs
      rfl
  | ctrl a body =>
      cases body <;> simp [Circ.runRots] at h
      subst rs
      rfl
  | seq _ _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | embed _ _ | ite _ _ _ | call _ _ _ =>
      simp [Circ.runRots] at h
  | forRange _ _ _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ | prim _ _ =>
      simp [Circ.runRots] at h

/-- Arbitrary sequence nesting produces one open run in the actual compiler. -/
theorem compile (h : Certificate dim env aenv off c rs ds Cs) (p : PendingRun) :
    Circ.toPPMPending p c = some (.nop,
      ⟨p.rots ++ rs, p.distinct ++ ds, p.ancNext⟩) := by
  induction h generalizing p with
  | leaf c rs _ hr _ _ => exact compile_leaf p c rs hr
  | seq _ _ iha ihb =>
      simp only [Circ.toPPMPending, iha, ihb, QParamPPMAST.appS, List.append_assoc]

/-- A complete run is the actual merged, allocated rotation emitter, including its final frame.
This equation prevents a proof from silently substituting a gate-by-gate replacement compiler. -/
theorem compile_closed (h : Certificate dim env aenv off c rs ds Cs) :
    Circ.toQParamPPMAST c = some (PendingRun.flush ⟨rs, ds, .lit 0⟩) := by
  simp only [Circ.toQParamPPMAST, h.compile, PendingRun.empty, PendingRun.emptyAt,
    List.nil_append, Option.map_some, QParamPPMAST.appS]

end Certificate

#verify_clean FormalRV.QParamSpecPPM.RunDictionary.Certificate.ideal_eq
#verify_clean FormalRV.QParamSpecPPM.RunDictionary.Certificate.compile_closed

end FormalRV.QParamSpecPPM.RunDictionary
