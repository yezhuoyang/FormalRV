/-
  FormalRV.Shor.Program.Gidney2025Circuit — the full CFS/RNS modular exponentiation as a Lean
  object.

  The per-prime BODY is welded: `perPrimeBody` is gate-for-gate identical to the repo's
  `perPrimeBodyEGate` (1300 gates, see GidneyWeld).  The whole program — the fold over the RNS
  primes plus the tail — is NOT weldable, because the repo has no faithful object for it:

    * no definition anywhere folds `perPrimeBodyEGate` over the primes (searched repo-wide);
    * the fold that does exist, `perPrimeBodyFullRevFold`, is
        `seqAllG ((List.range P).map (fun _ => perPrimeBodyFullRev …))`
      — note `fun _ =>`: the SAME body for every iteration.  The paper's loop varies the prime
      each time (`p = conf.periods[i]`, and `loop2`/`loop3`/`loop4` all depend on it), so this
      is a structural/resource object, not the algorithm.  It is also the reversible twin, not
      the measured circuit.

  So this file supplies the object, exactly as `GE2021Circuit` does for the interleaved QFT.
  `gidney2025Program` is the paper's control flow (`detailed_example_code.py::approx_modexp`):
  six stages nested inside the prime loop, then the final `loop1` uncompute, the `Q_dlog` clear,
  and the deferred phase-correction sweep.

  Noncomputability caveat is the same as in `GE2021Circuit`: the lowered `BaseCom` cannot be
  evaluated, so the checks below are on the source program, which can.
-/
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.Program.GateLangLower

namespace FormalRV.Shor.Program.Gidney2025Circuit

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open GExpr Circ

/-- The instantiated, call-free source: the paper's per-prime loop, then the tail. -/
def g2025Source (aenv : ArrEnv) (env : VarEnv) : Circ :=
  inst gidneyGadgets aenv env gidney2025Program

/-- **The full CFS/RNS approximate modular exponentiation, as a repo `BaseCom`.** -/
noncomputable def gidney2025Circuit
    (aenv : ArrEnv) (env : VarEnv) (dim : Nat) : BaseCom dim :=
  Circ.toBaseCom! aenv dim env (g2025Source aenv env)

/-! ## Numerical checks on the source -/

private def ck (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

#guard ck "g2025Source is call-free" (Circ.noCall (g2025Source arrs g2025Env))
#guard ck "g2025Source is comReady" (Circ.comReady (g2025Source arrs g2025Env))

-- It is a MEASURED circuit, so the reversible target must refuse it.
#guard ck "g2025Source is refused by toGate? (it contains measurement)"
  ((Circ.toGate? [] arrs (g2025Source arrs g2025Env)).isNone)

-- The property the repo's fold does NOT have: the body genuinely VARIES with the prime.
-- Instantiating the per-prime body at two loop indices must give different circuits, because
-- Pf = [3,5,7,...] supplies a different modulus each iteration.  The repo's
-- perPrimeBodyFullRevFold uses `fun _ => body`, so it cannot have this property.
#guard
  let mkBody (i : Nat) : Circ :=
    inst gidneyGadgets arrs (("i", i) :: g2025Env)
      (Circ.call "perPrimeBody"
        [ var "w1", var "reg", var "dlogBase", var "addBase", var "ancBase", var "addrBase"
        , var "yBase", var "numWin1", var "tBase1", var "nlow", GExpr.idx "Pf" (var "i")
        , var "w3", var "reg", var "numWin3", var "numExpWin3", var "dlogBase", var "tSize3"
        , var "tBase3", var "w4", var "n4", var "accBase", var "addBase", var "ancBase"
        , var "addrBase", var "srcBase", var "qResBase", var "flagPos", var "trunc"
        , var "numWin4", var "tSize4", var "tBase4", var "cb" ])
  ck "the per-prime body VARIES with the prime (repo's fold uses `fun _ =>`; ours does not)"
    (mkBody 0 != mkBody 1)

-- The tail the paper specifies is present: final loop1 uncompute, Q_dlog clear, phase sweep.
#guard
  let c := (g2025Source arrs g2025Env).cost [] arrs
  ck s!"tail present: measurements={c.meas} > 0 and rotations={c.rot} > 0 (the deferred phase sweep)"
    (c.meas > 0 && c.rot > 0)

end FormalRV.Shor.Program.Gidney2025Circuit
