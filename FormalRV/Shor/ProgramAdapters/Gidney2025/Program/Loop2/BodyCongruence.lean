/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2BodyCongruence — **THE TWO SHIPPED GADGET BODIES
  DEPEND ON THEIR CONSTANT ARGUMENT ONLY THROUGH THE GUARD.**

  Split out of `ModulusArgSwap.lean`.  `loadConstBodyG` and `prepMaskedPBodyG` are defined in
  `Gidney2025/Program/Inline.lean`, so — unlike the `foldl`/`seq`/`embed` laws these proofs use —
  they are Gidney-2025-specific and stay inside this column.

  Each body is `forRange "b" 0 WE (ite (testBit ⟨const⟩ b) …)`.  The constant occurs ONCE, in the
  guard, so equal guard values give equal denotations with no induction on the body.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Core.DenoteCongruence
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Inline
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2BodyCongruence

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.DenoteCongruence

/-! ## §2. ★★★★★ THE TWO BODIES, CONGRUENT IN THEIR CONSTANT ARGUMENT

Each body is `forRange "b" 0 WE (ite (testBit ⟨const⟩ b) …)`.  The constant occurs ONCE, in the
guard — so equal guard values give equal denotations, with no induction on the body. -/

/-- ★★★★★ **`loadConstBodyG` DEPENDS ON ITS CONSTANT ONLY THROUGH THE GUARD.** -/
theorem loadConstBodyG_denote_congr (env : VarEnv) (aenv : ArrEnv) (WE dE dE' : GExpr)
    (h : ∀ k, dE.eval (("b", k) :: env) aenv = dE'.eval (("b", k) :: env) aenv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (loadConstBodyG WE dE) s
      = Circ.denote env aenv (loadConstBodyG WE dE') s := by
  show (List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
      (fun acc k => Circ.denote (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv
        (Circ.ite (GPred.testBit dE (GExpr.var "b"))
          (Circ.X (GExpr.mul (GExpr.lit 3) (GExpr.var "b"))) Circ.skip) acc) s
    = (List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
      (fun acc k => Circ.denote (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv
        (Circ.ite (GPred.testBit dE' (GExpr.var "b"))
          (Circ.X (GExpr.mul (GExpr.lit 3) (GExpr.var "b"))) Circ.skip) acc) s
  refine foldl_congr_step _ _ _ (fun k _ a => ?_) s
  show (if (GPred.testBit dE (GExpr.var "b")).eval
          (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv then _ else _)
      = (if (GPred.testBit dE' (GExpr.var "b")).eval
          (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv then _ else _)
  show (if (dE.eval (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv).testBit
            ((GExpr.var "b").eval (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv) then _
        else _)
      = (if (dE'.eval (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv).testBit
            ((GExpr.var "b").eval (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv) then _
        else _)
  rw [h ((GExpr.lit 0).eval env aenv + k)]

/-- ★★★★★ **`prepMaskedPBodyG` LIKEWISE.** -/
theorem prepMaskedPBodyG_denote_congr (env : VarEnv) (aenv : ArrEnv) (WE pE pE' flagE : GExpr)
    (h : ∀ k, pE.eval (("b", k) :: env) aenv = pE'.eval (("b", k) :: env) aenv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (prepMaskedPBodyG WE pE flagE) s
      = Circ.denote env aenv (prepMaskedPBodyG WE pE' flagE) s := by
  show (List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
      (fun acc k => Circ.denote (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv
        (Circ.ite (GPred.testBit pE (GExpr.var "b"))
          (Circ.CX flagE (GExpr.mul (GExpr.lit 3) (GExpr.var "b"))) Circ.skip) acc) s
    = (List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
      (fun acc k => Circ.denote (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv
        (Circ.ite (GPred.testBit pE' (GExpr.var "b"))
          (Circ.CX flagE (GExpr.mul (GExpr.lit 3) (GExpr.var "b"))) Circ.skip) acc) s
  refine foldl_congr_step _ _ _ (fun k _ a => ?_) s
  show (if (pE.eval (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv).testBit
            ((GExpr.var "b").eval (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv) then _
        else _)
      = (if (pE'.eval (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv).testBit
            ((GExpr.var "b").eval (("b", (GExpr.lit 0).eval env aenv + k) :: env) aenv) then _
        else _)
  rw [h ((GExpr.lit 0).eval env aenv + k)]

/-! ## Verifier gate -/

#verify_clean loadConstBodyG_denote_congr
#verify_clean prepMaskedPBodyG_denote_congr

end FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2BodyCongruence
