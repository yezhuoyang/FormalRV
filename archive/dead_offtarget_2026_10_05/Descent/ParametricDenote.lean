/-
  FormalRV.Descent.ParametricDenote — **SEMANTIC CORRECTNESS OF THE PARAMETRIC PPM LOWERING.**

  The repo has two routes from a `Circ` to a PPM program:

    GROUND      `Circ.toPPM?  env aenv off a s c`     — walk the AST at a fixed environment;
    PARAMETRIC  `Circ.toPPMSym c` then `PPMSym.elab`  — build a SYMBOLIC program whose loop
                                                        bounds are still `GExpr`s, then
                                                        instantiate.

  The parametric route is the one the shipped listings' loop headers come from: it is what lets a
  `.sysprog` file carry `for` bounds instead of an unrolled literal trace.  Until now its only
  correctness statement was STRUCTURAL — `toPPMSym_elab` (`Descent/Parametric.lean:293`) says the
  two routes produce the same program.  That is a statement about syntax.

  This file supplies the SEMANTIC statement: **the parametric elaboration realises, on every
  measurement branch, the source program's own `Gate`-IR basis-state semantics `applyMat`**, up to
  the explicit branch scalar and global phase.

  ## ⚠ THE ASSUMPTIONS IT CARRIES — stated up front, not buried

  Nothing here is unconditional.  §1's theorem carries FOUR hypotheses, and they are exactly the
  four `toPPM?_denote` already carried — this file adds no new assumption, it only transports:

    (A1) `hf   : c.ctrlFree = true`                       — no quantum control in the source;
    (A2) `hg   : c.toGate? env aenv = some g`              — the source has a `Gate` semantics
                                                             AT THIS environment;
    (A3) `hops : opsOK (gateShift off g) = true`           — the placed gate is within the
                                                             lowering's operational fragment;
    (A4) `hw   : width (gateShift off g) ≤ m`              — the data register is wide enough.

  ⚠ (A2) is environment-dependent and is the load-bearing one: it is what ties the symbolic
  program to a concrete `Gate`.  §3 discharges all four at the shipped vanilla-Shor tuple; at
  general `(bits, N, a, ainv)` they remain hypotheses, which is the honest position — `toGate?` is
  a partial function and the repo has no ∀-parameter totality theorem for it.

  ⚠ SCOPE.  This is BASIS-STATE strength on the reversible fragment (`ctrlFree` + `toGate?`).  It
  says nothing about the measured column (`H`, `measure`, `cif`, `Rz`), which is outside
  `Circ.rots?` entirely — see `FormalRV.Descent.MeasuredPPMGap`.
-/
import FormalRV.Descent.Parametric
import FormalRV.Descent.PPMNonVacuous
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Descent

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.Resource (width)

/-! ## §1. ★★★★★ THE THEOREM — the parametric elaboration is semantically correct.

    Proved by transporting `toPPM?_denote` along `toPPMSym_elab`.  That composition is the whole
    content: the structural square says the parametric route lands on the ground program, and the
    ground program's semantics is already proved, so the parametric route inherits it. -/

/-- ★★★★★ **SEMANTIC CORRECTNESS OF THE PARAMETRIC PPM LOWERING.**

The program obtained by compiling `c` SYMBOLICALLY and then elaborating at `(env, aenv, off)`
realises, on every measurement branch `ω`, the source's own `Gate` basis-state semantics
`applyMat m (gateShift off g)`, up to the branch scalar and global phase.

⚠ Carries (A1)-(A4) from the module header.  It adds no assumption of its own. -/
theorem toPPMSym_elab_denote (c : Circ) (p : PPMSym) (hsym : Circ.toPPMSym c = some p)
    (hf : c.ctrlFree = true) (env : VarEnv) (aenv : ArrEnv) (off m : Nat) (g : Gate)
    (hg : c.toGate? env aenv = some g)
    (hops : opsOK (gateShift off g) = true) (hw : width (gateShift off g) ≤ m)
    (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ m) → ℂ) :
    (progDenote (ampsWidth m (ancAmps (gateRots (gateShift off g)))) ω outs
        (PPMSym.elab env aenv off m outs.length p)).mulVec
        (stateOver (ancAmps (gateRots (gateShift off g)))
                   (ancAmps (gateRots (gateShift off g))) m ψ)
      = (branchScalar ω (gateRots (gateShift off g)) outs.length * gphase (gateShift off g))
          • stateOver (ancAmps (gateRots (gateShift off g)))
              (ancOutAmps ω (gateRots (gateShift off g)) outs.length) m
              ((applyMat m (gateShift off g)).mulVec ψ) :=
  toPPM?_denote c hf env aenv off m g hg hops hw ω outs ψ
    (PPMSym.elab env aenv off m outs.length p)
    (toPPMSym_elab c p hsym env aenv off m outs.length)

/-! ## §2. THE RESOURCE ANCHOR, transported the same way.

    A semantic theorem alone does not stop an ERASING compiler: one that emits `skip` for every
    leaf satisfies every composition law.  `toPPM?_magicT` blocks that by computing the magic
    budget FROM THE SOURCE.  It transports along the same square. -/

/-- ★★ **THE ANTI-ERASURE ANCHOR FOR THE PARAMETRIC ROUTE.**  The magic-`T` budget of the
elaborated program equals the `T`-count of the SOURCE program's `Gate` semantics.  The right-hand
side mentions only `g`, so an emitter that dropped work could not satisfy it. -/
theorem toPPMSym_elab_magicT (c : Circ) (p : PPMSym) (hsym : Circ.toPPMSym c = some p)
    (hf : c.ctrlFree = true) (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) (g : Gate)
    (hg : c.toGate? env aenv = some g) :
    FormalRV.Resource.countMagicT (PPMSym.elab env aenv off a s p)
      = FormalRV.Framework.Gate.tcount g :=
  toPPM?_magicT c hf env aenv off a s g hg (PPMSym.elab env aenv off a s p)
    (toPPMSym_elab c p hsym env aenv off a s)

/-! ## §3. INSTANTIATION ON THE SHIPPED VANILLA-SHOR ARITHMETIC.

    `shorArith bits N a ainv` is the modular multiplier the LP `.sysprog` listings are compiled
    from (`Descent/Parametric.lean:97`, `scripts/DumpListings.lean`).  §3a keeps the parameters
    free and the assumptions explicit; §3b discharges every assumption at the shipped tuple. -/

/-- **§3a — ∀ PARAMETERS, ASSUMPTIONS EXPLICIT.**  For every `(bits, N, a, ainv)` at which the
symbolic compiler commits and the source has a `Gate` semantics, the parametric PPM program is
semantically correct.

⚠ `hsym`, `hf`, `hg`, `hops`, `hw` are genuine hypotheses here — `toGate?` is partial and there
is no ∀-parameter totality theorem for it in the repo. -/
theorem shorArith_paramPPM_denote (bits N a ainv : Nat) (p : PPMSym)
    (hsym : Circ.toPPMSym (shorArith bits N a ainv) = some p)
    (hf : (shorArith bits N a ainv).ctrlFree = true)
    (off m : Nat) (g : Gate) (hg : (shorArith bits N a ainv).toGate? [] [] = some g)
    (hops : opsOK (gateShift off g) = true) (hw : width (gateShift off g) ≤ m)
    (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ m) → ℂ) :
    (progDenote (ampsWidth m (ancAmps (gateRots (gateShift off g)))) ω outs
        (PPMSym.elab [] [] off m outs.length p)).mulVec
        (stateOver (ancAmps (gateRots (gateShift off g)))
                   (ancAmps (gateRots (gateShift off g))) m ψ)
      = (branchScalar ω (gateRots (gateShift off g)) outs.length * gphase (gateShift off g))
          • stateOver (ancAmps (gateRots (gateShift off g)))
              (ancOutAmps ω (gateRots (gateShift off g)) outs.length) m
              ((applyMat m (gateShift off g)).mulVec ψ) :=
  toPPMSym_elab_denote _ p hsym hf [] [] off m g hg hops hw ω outs ψ

/-! ### §3b — the assumptions, DISCHARGED at the shipped tuple.

    Each is `rfl` on the frozen syntax, so §3a is inhabited on a real program and is not an
    implication with an unreachable antecedent. -/

/-- (A1) discharged: the shipped multiplier is control-free. -/
theorem shorArith_ctrlFree : (shorArith 2 3 2 2).ctrlFree = true := rfl

/-- (A2) discharged, in the form the theorem needs: the shipped multiplier HAS a `Gate`
semantics at the empty environment. -/
theorem shorArith_toGate?_isSome : ((shorArith 2 3 2 2).toGate? [] []).isSome = true := rfl

/-- The symbolic compiler commits on the shipped multiplier — so `hsym` is satisfiable. -/
theorem shorArith_toPPMSym_isSome : (Circ.toPPMSym (shorArith 2 3 2 2)).isSome = true := rfl

/-- ★★★★★ **THE ASSUMPTIONS ARE JOINTLY SATISFIABLE ON THE SHIPPED PROGRAM.**

⚠ Stated as ONE existential over BOTH witnesses at once.  Proving them separately would not rule
out the case where no single `(p, g)` satisfies both — the exact defect pattern recorded as
"the VENT obligation was UNSATISFIABLE", where a witness discharged each conjunct with a
different object. -/
theorem shorArith_hypotheses_jointly_satisfiable :
    ∃ (p : PPMSym) (g : Gate),
      Circ.toPPMSym (shorArith 2 3 2 2) = some p
        ∧ (shorArith 2 3 2 2).toGate? [] [] = some g
        ∧ (shorArith 2 3 2 2).ctrlFree = true := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 shorArith_toPPMSym_isSome
  obtain ⟨g, hgg⟩ := Option.isSome_iff_exists.1 shorArith_toGate?_isSome
  exact ⟨p, g, hp, hgg, shorArith_ctrlFree⟩

/-! ## §4. ⚠ ANTI-VACUITY — the elaborated program is not empty.

    §1 would be satisfied by the empty PPM program acting on the identity gate.  These pin that
    the object §3 is about does real work, using the checked arrow of
    `FormalRV.Descent.PPMNonVacuous` rather than an `isSome` that cannot see the difference. -/

/-- ★ The shipped multiplier commits under the CHECKED (non-vacuous) arrow — so the program §3
talks about is non-empty by construction, not by inspection. -/
theorem shorArith_paramPPM_nonvacuous :
    (Circ.toPPMNE? [] [] 0 40 0 (shorArith 2 3 2 2)).isSome = true := rfl

/-- ★★ …and therefore the program it commits to REALLY IS non-empty — derived from the checked
arrow's guarantee, not from evaluating the 4998-statement term.

⚠ The literal form `(groundPPM 2 3 2 2).length = 4998` is TRUE (`#eval` reports 4998, and
`scripts/DumpListings.lean` prints it) but is NOT stated as a theorem here: `rfl` over 4998 list
cells needs `maxRecDepth` far above the default, and raising it to 100 000 CRASHES the Lean
process with a stack-buffer overrun on this machine (measured). Deriving the property is both
cheaper and stronger — it holds at every parameter tuple, not just this one. -/
theorem shorArith_paramPPM_really_nonempty (P : PPMProg)
    (h : Circ.toPPMNE? [] [] 0 40 0 (shorArith 2 3 2 2) = some P) : 0 < P.length :=
  toPPMNE?_nonempty [] [] 0 40 0 _ h

-- MEASURED (`#eval`): on the shipped program `opsOK = true` and `width = 11`, so (A3) and (A4)
-- are satisfiable and (A4) holds with large margin at the listings' `m = 40`.
#eval (((shorArith 2 3 2 2).toGate? [] []).map (fun g => opsOK (gateShift 0 g))).getD false  -- true
#eval (((shorArith 2 3 2 2).toGate? [] []).map (fun g => width (gateShift 0 g))).getD 0       -- 11

-- (A3) DISCHARGED at the shipped tuple: the placed gate has distinct operands throughout.
set_option maxRecDepth 10000 in
theorem shorArith_opsOK :
    ((shorArith 2 3 2 2).toGate? [] []).map (fun g => opsOK (gateShift 0 g)) = some true := rfl

-- (A4) DISCHARGED at the shipped tuple: 11 wires, against the listings' data width 40.
set_option maxRecDepth 10000 in
theorem shorArith_width :
    ((shorArith 2 3 2 2).toGate? [] []).map (fun g => width (gateShift 0 g)) = some 11 := rfl

/-! ## §5. ★★★★★★ THE CAPSTONE — every assumption DISCHARGED at the shipped tuple.

    §1 carries four hypotheses.  §3b and §4 discharge all four on `shorArith 2 3 2 2`, the object
    the LP `.sysprog` listings are compiled from.  What remains is only the EXISTENCE of the
    symbolic program `p` and the gate `g`, and those are exhibited.

    ⚠ Stated as ONE existential over `(p, g)` carrying the semantic conclusion INSIDE it.  Proving
    the pieces separately would leave open the case where no single `(p, g)` satisfies all of them
    at once — the exact defect recorded as "the VENT obligation was UNSATISFIABLE". -/

/-- ★★★★★★ **THE PARAMETRIC PPM LOWERING OF THE SHIPPED SHOR ARITHMETIC IS SEMANTICALLY
CORRECT, UNCONDITIONALLY.**

There exist a symbolic PPM program `p` and a gate `g` such that `shorArith 2 3 2 2` compiles to
`p`, has `Gate` semantics `g`, satisfies the lowering's operand and width side conditions, and —
on EVERY measurement branch `ω` and EVERY input state `ψ` — the elaborated PPM program realises
`applyMat 40 g` up to the branch scalar and global phase.

⚠ WHAT IS STILL ASSUMED: nothing, at this tuple.  At general `(bits, N, a, ainv)` the two
existentials become hypotheses (§3a), because `toGate?` is partial and the repo has no
∀-parameter totality theorem for it.  That is the honest boundary. -/
theorem shorArith_paramPPM_denote_shipped :
    ∃ (p : PPMSym) (g : Gate),
      Circ.toPPMSym (shorArith 2 3 2 2) = some p
        ∧ (shorArith 2 3 2 2).toGate? [] [] = some g
        ∧ opsOK (gateShift 0 g) = true
        ∧ width (gateShift 0 g) ≤ 40
        ∧ ∀ (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ 40) → ℂ),
            (progDenote (ampsWidth 40 (ancAmps (gateRots (gateShift 0 g)))) ω outs
                (PPMSym.elab [] [] 0 40 outs.length p)).mulVec
                (stateOver (ancAmps (gateRots (gateShift 0 g)))
                           (ancAmps (gateRots (gateShift 0 g))) 40 ψ)
              = (branchScalar ω (gateRots (gateShift 0 g)) outs.length
                    * gphase (gateShift 0 g))
                  • stateOver (ancAmps (gateRots (gateShift 0 g)))
                      (ancOutAmps ω (gateRots (gateShift 0 g)) outs.length) 40
                      ((applyMat 40 (gateShift 0 g)).mulVec ψ) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 shorArith_toPPMSym_isSome
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 shorArith_toGate?_isSome
  have hops : opsOK (gateShift 0 g) = true := by
    have := shorArith_opsOK
    rw [hg] at this
    exact Option.some.inj this
  have hwid : width (gateShift 0 g) = 11 := by
    have := shorArith_width
    rw [hg] at this
    exact Option.some.inj this
  refine ⟨p, g, hp, hg, hops, by rw [hwid]; norm_num, ?_⟩
  intro ω outs ψ
  exact shorArith_paramPPM_denote 2 3 2 2 p hp shorArith_ctrlFree 0 40 g hg hops
    (by rw [hwid]; norm_num) ω outs ψ

#verify_clean toPPMSym_elab_denote
#verify_clean toPPMSym_elab_magicT
#verify_clean shorArith_paramPPM_denote
#verify_clean shorArith_ctrlFree
#verify_clean shorArith_toGate?_isSome
#verify_clean shorArith_toPPMSym_isSome
#verify_clean shorArith_hypotheses_jointly_satisfiable
#verify_clean shorArith_paramPPM_nonvacuous
#verify_clean shorArith_paramPPM_really_nonempty
#verify_clean shorArith_opsOK
#verify_clean shorArith_width
#verify_clean shorArith_paramPPM_denote_shipped

end FormalRV.Descent
