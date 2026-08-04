/-
  FormalRV.Shor.ProgramAdapters.GE2021.Coset.HadamardChannel
  ══════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE FIRST NON-IDENTITY THEOREM ABOUT THE GADGET THAT CREATES THE
  SUPERPOSITION.**

  ## The situation this fixes

  `hadamards` (`GidneyPrograms.lean:73-75`) is the frozen library's `npar_H` — the loop of Hadamards
  that puts the exponent register into uniform superposition.  It is LIVE in both programs.

  On every rail the repo could previously reach it, it is PROVED TO BE THE IDENTITY:
  * `Coset/Bodies.hadamardsBody_denote_is_identity` (`:315`) — `Circ.denote` sends `.H` to identity;
  * `Coset/Functional.hadamards_toGate_acts_as_identity` (`:237`) — same on the `Gate` rail;
  * `Coset/Bodies.hadamardsBody_not_basisDefined` (`:306`) — and the repo says so out loud.

  Those are true statements about a circuit with its Hadamards deleted.  The only H-faithful fact in
  the tree was `CircBaseComBridge.toBaseCom_hadamards_witness` (`:316`) — one `rfl`, pinned at
  `base = 5`, `n = 3`.  There was no ∀-parameter version, so nothing above it could say the gadget
  prepares anything at all.

  ## What §2 proves

      hadamardsBody baseE nE  lowers to  embedU (npar n (fun k => H (off + base + k)))

  up to `c_equiv`, at EVERY `dim`, `aenv`, `env`, `off`, and every `n`.

  ⇒ `npar` is the form the repo's unitary theory speaks: `npar_H_well_typed`
  (`Core/UnitaryOps.lean:866`), `uc_eval_npar_H_succ` (`:880`), and
  `QPE/PhaseKickback/UniformSuperpositionEigenstate.npar_H_kron_zeros_pure_eq_uniform_sum` (`:113`).
  Landing this is what puts the shipped gadget in contact with all of them.

  ## Method

  Nothing here is bespoke.  It is `FoldAlgebra.toBaseCom_forRange_blockProd` (every `forRange` is a
  `blockProd`) composed with `FoldAlgebra.blockProd_embedU_npar` (a measurement-free sweep is `npar`).
  ⇒ The same two steps apply to any other single-gate loop in the library; this module is the first
  instance, not a one-off.

  ⚠ **NOT claimed here:** that `cosetPrepFromZero` prepares the uniform superposition.  That needs a
  SHIFTED form of `npar_H_kron_zeros_pure_eq_uniform_sum`, which is stated at `dim = m` with the
  register at base `0`, whereas the shipped sweep sits at an arbitrary `regBase` inside a much larger
  `dim`.  That is a real theorem about `pad_u` and kron factorisation and it is not attempted.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Bodies
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.FoldAlgebra
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021CosetHadamardChannel

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (npar)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021CosetBodies (hadamardsBody)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
  (blockProd toBaseCom_forRange_blockProd blockProd_embedU_npar)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE LOWERING -/

/-- **★★★★ THE HADAMARD SWEEP LOWERS TO A `blockProd` OF GENUINE `embedU (H …)` CELLS.**

`hbase` says the base expression does not itself depend on the loop variable — true for every call
site, where it is a plain `.var`.  Without it the "base" could differ per bit and the sweep would not
be a `npar` at all, so it is the right hypothesis to state rather than to assume silently. -/
theorem hadamardsBody_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (baseE nE : GExpr) (base : Nat)
    (hbase : ∀ k, baseE.eval (("i", k) :: env) aenv = base) :
    (hadamardsBody baseE nE).toBaseCom aenv dim env off
      = some (blockProd (fun k => Com.embedU (BaseUCom.H (off + (base + k))))
          (List.range (nE.eval env aenv - (GExpr.lit 0).eval env aenv))) := by
  refine toBaseCom_forRange_blockProd aenv env off "i" (.lit 0) nE _ _ (fun k => ?_)
  show some (Com.embedU (BaseUCom.H (off
      + (GExpr.add baseE (GExpr.var "i")).eval (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)))
    = _
  have hi : (GExpr.var "i").eval (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = k := by
    show (((("i", (GExpr.lit 0).eval env aenv + k) :: env).find?
      (fun p => p.1 == "i")).map (·.2)).getD 0 = k
    simp
    rfl
  show some (Com.embedU (BaseUCom.H (off
      + (baseE.eval (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
        + (GExpr.var "i").eval (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)))) = _
  rw [hi, hbase]

/-! ## §2. ★★★★★ THE CHANNEL — the sweep IS `npar` -/

/-- **★★★★★ THE SHIPPED HADAMARD SWEEP IS `npar` OF HADAMARDS, ON THE DENSITY RAIL.**

At every `dim`, `aenv`, `env`, `off` and every loop bound.  This is the statement that makes the
gadget answerable to `npar_H_well_typed`, `uc_eval_npar_H_succ` and the uniform-superposition
results — none of which can see a `Circ`.

⇒ Contrast `Coset/Bodies.hadamardsBody_denote_is_identity`: the SAME gadget, on `Circ.denote`, is the
identity.  Both are true; only this one is about the circuit the paper describes. -/
theorem hadamardsBody_c_equiv_npar (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (baseE nE : GExpr) (base : Nat)
    (hbase : ∀ k, baseE.eval (("i", k) :: env) aenv = base) :
    ∃ C : BaseCom dim,
      (hadamardsBody baseE nE).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (Com.embedU (npar (nE.eval env aenv)
          (fun k => BaseUCom.H (off + (base + k))))) := by
  refine ⟨_, hadamardsBody_toBaseCom dim aenv env off baseE nE base hbase, ?_⟩
  have hz : nE.eval env aenv - (GExpr.lit 0).eval env aenv = nE.eval env aenv := by
    show nE.eval env aenv - 0 = _
    omega
  rw [hz]
  exact blockProd_embedU_npar hd _ _

/-! ## §3. ⚠ THE ANCHOR AND THE NEGATIVE CONTROL -/

/-- ⚠★★★ **The subject is the FROZEN library's gadget.**

`Coset/Bodies.hadamards_is_library` is the `rfl` that pins `hadamardsBody (.var "base") (.var "n")` to
`gidneyGadgets.find "hadamards"`; restated here so this module's claim to be about the shipped program
is visible at the point of use rather than one import away. -/
theorem subject_is_the_frozen_gadget :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "hadamards").map (·.body))
      = some (hadamardsBody (.var "base") (.var "n")) :=
  FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamards_is_library

/-- ⚠★★★★ **THE CONTROL THAT MAKES §2 MEAN SOMETHING: the same gadget is the IDENTITY on `denote`.**

So §2's content is entirely in the choice of rail.  A reader who cited a `denote`-level or `toGate`
-level result as "the superposition step is correct" would be citing a theorem about a circuit with no
Hadamards in it — which is what `hadamardsBody_not_basisDefined` warns about and what this pair makes
impossible to overlook. -/
theorem the_same_gadget_is_identity_on_denote (env : VarEnv) (aenv : ArrEnv) (baseE nE : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (hadamardsBody baseE nE) s = s :=
  FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamardsBody_denote_is_identity
    env aenv baseE nE s

/-- ⚠★★ **And the lowered term is not empty**: at `n = 3` the sweep really contributes three
`embedU (H …)` cells, so §2 is not a theorem about `cskip`. -/
theorem lowering_is_not_empty (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (hadamardsBody (.lit 5) (.lit 3)).toBaseCom aenv dim env 0
      = some (Com.useq (Com.useq (Com.useq Com.cskip
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 0))))))
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 1))))))
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 2)))))) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetHadamardChannel.hadamardsBody_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetHadamardChannel.hadamardsBody_c_equiv_npar
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetHadamardChannel.subject_is_the_frozen_gadget
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetHadamardChannel.the_same_gadget_is_identity_on_denote
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetHadamardChannel.lowering_is_not_empty

end

end FormalRV.Shor.ProgramAdapters.GE2021CosetHadamardChannel
