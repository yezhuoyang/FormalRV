import FormalRV.Shor.ProgramAdapters.SignedBranchRealize

/-!
# ⚠★★★★★★ BLOCKER 1, DIAGNOSED EXACTLY — why no two atoms can currently be chained

## The obstruction

`CircuitCert.comp` requires `henv : B.env = A.env`, because `Circ.toBaseCom` lowers `Circ.seq a b` at
ONE environment.  But each `AtomicCert` carries its gadget's OWN parameter environment:

    cxCascade      ["n","cStride","cBase","tStride","tBase"]   → cxEnv n …
    loadConst      ["W","d"]                                   → [("W",W),("d",d)]
    prepMaskedP    ["W","p","flag"]                            → [("W",W),("p",…),("flag",…)]
    finalCxCascade ["n"]                                       → [("n",n)]
    accYSwapG      ["bits","aBase","aStride","yBase","yStride"] → aySwEnv …

`loadConst` and `prepMaskedP` both bind `W`; `cxCascade` and `finalCxCascade` both bind `n`.  A single
environment gives each NAME one VALUE (§1), so two gadgets that need different widths cannot share
one — and `henv` is then unsatisfiable.  Even for disjoint names the envs differ as LISTS, so `henv`
fails anyway.

⇒ `CertChain.step` has never been applied to two real gadgets, and it cannot be, as things stand.
This is why the chain was only ever exercised by a single-atom witness.

## The root cause: atoms are modelled on the wrong object

An atom's body is the RAW gadget body, with its parameters still free, read at a gadget-specific env.
The program's actual call site is `Circ.call name args`, and `Circ.expand1` substitutes the arguments
(`GateLang.lean:413-415`: `d.body.substE (d.params.zip args)`), producing a body with NO parameters
left — one that lives in the CALLER'S environment, which every gadget in the program shares.

So the certifiable object is the EXPANDED CALL, not the raw body.

## What closing it needs — and what already exists

`toBaseCom_substE` (`CircBaseComCongr.lean:377`) is the master key and is already proved:

    (c.substE σ).toBaseCom aenv dim env off = c.toBaseCom aenv dim (sigmaEval σ env ++ env) off

So the expanded call's lowering equals the raw body's lowering at `sigmaEval σ env ++ env`.  With
literal arguments `sigmaEval σ env` is exactly the gadget's parameter environment.

⚠⚠ CORRECTION — THIS SECTION'S CONCLUSION WAS WRONG, AND `SignedCallSite` CLOSES THE BLOCKER.

I concluded here that the missing piece was an ENV-WEAKENING congruence (lowering at `paramEnv ++ env`
= lowering at `paramEnv`), that no such lemma existed, and that closing this needed real work in a
lower layer.  The OBSTRUCTION diagnosis (§1) is correct and stands.  The REMEDY was wrong: no new
congruence is needed at all.

`toBaseCom_substE_litSub` (`CircBaseComCongr.lean:550`) already gives

    (c.substE (litSub β)).toBaseCom aenv dim env off = c.toBaseCom aenv dim (β ++ env) off

and instantiating it at `env = []` makes `β ++ [] = β`.  So a gadget's SUBSTITUTED body at the EMPTY
environment is its raw body at its own parameter environment — no weakening required, because the
substituted body has no parameters to look up.  Every gadget can then be certified at `env = []`, and
`henv` becomes `[] = []`.

⇒ I searched for the wrong statement shape (a congruence in `env`) when the repo held the right one (a
substitution lemma eliminating `env`).  See `SignedCallSite`, where two real gadgets are chained.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. ONE ENVIRONMENT GIVES ONE VALUE — the obstruction, as a theorem -/

/-- **⚠★★★★★★ A SHARED ENVIRONMENT FORCES A SHARED PARAMETER VALUE.**

`GExpr.eval` is a function of the environment, so if `loadConst` and `prepMaskedP` are lowered at the
SAME env — which `CircuitCert.comp`'s `henv` demands — their `W` parameters are the same number.  The
frozen program calls them at different widths, so no such env exists.

This is the whole of blocker 1, in one line. -/
theorem shared_env_forces_equal_param (E : VarEnv) (s : String) (v v' : Nat)
    (h : GExpr.eval E [] (.var s) = v) (h' : GExpr.eval E [] (.var s) = v') : v = v' := by
  rw [← h, ← h']

/-- …and the collision is real: `loadConst` and `prepMaskedP` both declare a parameter named `W`. -/
theorem loadConst_prepMaskedP_share_the_name_W :
    "W" ∈ (["W", "d"] : List String) ∧ "W" ∈ (["W", "p", "flag"] : List String) := by
  constructor <;> simp

/-- **★ AND `henv` FAILS EVEN WITHOUT A COLLISION** — the environments are compared as LISTS, so two
gadgets with entirely disjoint parameter names still cannot satisfy `B.env = A.env`.

So the obstruction is not merely about `W`: it is structural to modelling an atom at its own
parameter environment. -/
theorem disjoint_param_envs_are_still_unequal (n W d : Nat) :
    ([("n", n)] : VarEnv) ≠ [("W", W), ("d", d)] := by
  intro h
  have : ([("n", n)] : VarEnv).length = ([("W", W), ("d", d)] : VarEnv).length := by rw [h]
  simp at this

/-! ## §2. WHAT THE REPAIRED ATOM MUST LOOK LIKE

Recorded as a definition so the target is concrete, even though the contracts needed to inhabit it do
not exist yet. -/

/-- The object a repaired atom should certify: the EXPANDED CALL SITE, which carries no free
parameters and therefore lives in the caller's environment.

`Circ.expand envD k (Circ.call name args)` substitutes `args` for the gadget's parameters
(`Circ.expand1`, `GateLang.lean:413-415`), so all atoms of one program share one environment and
`CircuitCert.comp`'s `henv` becomes trivially satisfiable. -/
def callSiteBody (name : String) (args : List GExpr) (k : Nat) : Circ :=
  Circ.expand envD k (Circ.call name args MapExpr.idM)

/-- **★ AT `k = 0` IT IS STILL A `call`** — expansion is the identity at zero fuel
(`GateLang.lean:435`), so a repaired atom must use `k ≥ 1`.  Recorded because `⟨0, rfl⟩` discharges
the current `inlined` field, and that witness would be exactly wrong here. -/
theorem callSiteBody_zero_is_unexpanded (name : String) (args : List GExpr) :
    callSiteBody name args 0 = Circ.call name args MapExpr.idM := rfl

/-- **★ AND ONE STEP OF EXPANSION SUBSTITUTES THE ARGUMENTS** — the property that removes the
parameters, and hence the per-gadget environment. -/
theorem callSiteBody_one_substitutes (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d) :
    callSiteBody name args 1 = d.body.substE (d.params.zip args) := by
  show Circ.expand envD 0 ((Circ.call name args MapExpr.idM).expand1 envD) = _
  show (Circ.call name args MapExpr.idM).expand1 envD = _
  simp only [Circ.expand1, hd]

#verify_clean shared_env_forces_equal_param
#verify_clean loadConst_prepMaskedP_share_the_name_W
#verify_clean disjoint_param_envs_are_still_unequal
#verify_clean callSiteBody_zero_is_unexpanded
#verify_clean callSiteBody_one_substitutes

end FormalRV.Shor.ProgramAdapters.SignedBasis
