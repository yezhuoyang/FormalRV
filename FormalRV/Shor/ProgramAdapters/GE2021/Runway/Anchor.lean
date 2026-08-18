/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Anchor
  ──────────────────────────────────────────────────
  SHARED SUPPORT: the ANTI-LOOKALIKE LINK for the carry-runway leaf, and its lowering to the
  repo's verified `cuccaro_n_bit_adder_full`.

  ## Which obligation this discharges

  NONE.  It binds `Runway/Base.lean`'s `cAdderB` to the SHIPPED library gadget
  (`gidneyGadgets "cuccaroAdder"`, by `rfl`) and lowers it through `Circ.toGate`.  Only the
  FUNCTIONAL column consumes it; the LAYOUT and COST columns deliberately do not.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Contract.*` — a term-level lowering is not an obligation.
  * `GE2021/Runway/Layout.lean` and `GE2021/Runway/Cost.lean` — neither needs this file, and this
    file must not become a hub they route through.

  Moved verbatim from `GE2021RunwayCertificate` §1 (`cAdderB_lit`, `cAdderB_expands`,
  `adder_toGateB`) and §2 (`noVar_k_rwBaseE`, which needs `Equiv.noVar` and so cannot sit in
  `Runway/Base.lean`).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.ProgramAdapters.Equiv
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Anchor
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets arrs)
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.Equiv
open FormalRV.Shor.ProgramAdapters.CircGateBridge

set_option autoImplicit false
set_option maxRecDepth 40000

/-- At literal arguments `cAdderB` IS `Equiv.cAdder` — substitution is syntactic. -/
theorem cAdderB_lit (n q : Nat) : cAdderB (.lit n) (.lit q) = cAdder n q := rfl

/-- **THE ANTI-LOOKALIKE LINK.**  The library's own `"cuccaroAdder"` gadget, expanded, IS
`cAdderB` at literal arguments.  Editing the gadget breaks this by `rfl` failure, which is the
binding check: everything below is about the program, not about a copy of it. -/
theorem cAdderB_expands (n q : Nat) :
    Circ.expand gidneyGadgets 3 (.call "cuccaroAdder" [.lit n, .lit q] MapExpr.idM)
      = cAdderB (.lit n) (.lit q) := rfl

/-- **THE BASE-SYMBOLIC LOWERING.**  `cAdderB` lowers to the repo's verified
`cuccaro_n_bit_adder_full` at the EVALUATED width and base, in any environment.

The one side condition is honest and syntactic: the base expression must not mention the adder's
OWN inner binder `"k"` (otherwise the base would move from iteration to iteration and the term
would not be an adder at all).  It is discharged by `Equiv.eval_cons_of_noVar`.

No side condition is needed on `nE`: `Circ.toGate` evaluates a loop BOUND in the OUTER
environment, so the width never sees the inner binder. -/
theorem adder_toGateB (env : VarEnv) (nE qE : GExpr) (hq : noVar "k" qE = true) :
    Circ.toGate env (cAdderB nE qE)
      = cuccaro_n_bit_adder_full (nE.eval env) (qE.eval env) := by
  rw [cAdderB, toGate_seq]
  have hH : Circ.toGate env (.forRangeH "k" (.lit 0) nE (cMajBodyB qE))
      = cuccaro_maj_chain (nE.eval env) (qE.eval env) := by
    have h := toGate_forRangeH_fixed env "k" (.lit 0) nE (cMajBodyB qE)
      cuccaro_maj_chain (fun s => cuccaro_MAJ s (s + 1) (s + 2)) (qE.eval env)
      (fun _ => rfl) (fun _ _ => rfl)
      (by
        intro k
        have hv : qE.eval (("k", k) :: env) = qE.eval env := eval_cons_of_noVar hq k env
        simp [cMajBodyB, Circ.toGate, GExpr.eval, hv, cuccaro_MAJ, Nat.mul_comm])
    simpa using h
  have hD : Circ.toGate env (.forRangeDown "k" nE (cUmaBodyB qE))
      = cuccaro_uma_chain_reverse (nE.eval env) (qE.eval env) := by
    rw [toGate_forRangeDown_hi]
    exact toGate_forRangeDown env "k" (cUmaBodyB qE) cuccaro_uma_chain_reverse
      (fun s => cuccaro_UMA s (s + 1) (s + 2)) (qE.eval env)
      (fun _ => rfl) (fun _ _ => rfl)
      (by
        intro k
        have hv : qE.eval (("k", k) :: env) = qE.eval env := eval_cons_of_noVar hq k env
        simp [cUmaBodyB, Circ.toGate, GExpr.eval, hv, cuccaro_UMA, Nat.mul_comm])
      (nE.eval env)
  rw [hH, hD]
  rfl

/-! ## §2. ★★★ THE RELOCATED LEAF — the carry-runway piece, after the contiguous repair

`rwBaseE` (the interleaved `q + p·(2·pieceLen+1)`) is GONE, and with it `noVar_k_rwBaseE`.  The
non-capture facts below replace it, and — this is the point — they are CONSUMED, by
`piece_represents`.  Two unconsumed `rfl` clauses would be a textbook instance of this repo's own
"checker clause never instantiated" vacuity.

⚠ A TERM-LEVEL `relocAdder_toGateB` MIRRORING `adder_toGateB` CANNOT BE BUILT, and the reason is
recorded rather than worked around.  `Coset/Anchor.lean:52-57`: the shipped `relocMajChain` /
`relocUmaChainRev` use plain `forRange` for BOTH sweeps, while the repo's `cuccaro_maj_chain`
recurses head-first and `cuccaro_uma_chain_reverse` tail-first — so neither
`Equiv.toGate_forRangeH` nor `toGate_forRangeDown` applies and the emitted `Gate.seq` ASSOCIATION
differs from `relocatedAdderCircuit`'s.  MEASURED there:
`Circ.toGate [] (cRelocAdderB (.lit 4) (.lit 0) (.lit 8)) = relocatedAdderCircuit 0 8 4` is FALSE
(also at n = 2); the two agree only after flattening.

The ACTION level is where they DO agree, and that agreement is already proved and `#verify_clean`'d
at every parameter: `GE2021CosetAnchor.relocAdder_represents` (`Coset/Anchor.lean:496`).  This
section REUSES it — it does not rederive it. -/

/-- The relocated chains' inner binder `"k"` does not occur in piece `p`'s ACCUMULATOR base. -/
theorem noVar_k_rwAccBaseE : noVar "k" rwAccBaseE = true := rfl

/-- …nor in its ADDEND base. -/
theorem noVar_k_rwAddBaseE : noVar "k" rwAddBaseE = true := rfl

/-- **THE ANTI-LOOKALIKE LINK for the RELOCATED leaf.**  The library's own `"relocAdder"` gadget,
expanded at fuel 3, IS `cRelocAdderB` at symbolic arguments.  Editing either shipped chain breaks
this by `rfl` failure. -/
theorem cRelocAdderB_expands (nE accE addE : GExpr) :
    Circ.expand gidneyGadgets 3 (.call "relocAdder" [nE, accE, addE] MapExpr.idM)
      = cRelocAdderB nE accE addE := rfl

/-- …and `Coset/Anchor`'s already-certified `relocX` is that same object at its three variables,
so the two columns are provably talking about ONE circuit. -/
theorem relocX_is_cRelocAdderB :
    FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX
      = cRelocAdderB (.var "n") (.var "accBase") (.var "addBase") := rfl

/-- **THE ENVIRONMENT TRANSPORT.**  Piece `p` read in the RUNWAY's environment (where the two
bases are the EXPRESSIONS `rwAccBaseE` / `rwAddBaseE`) acts exactly as `relocX` read in
`Coset/Anchor`'s `rEnv` (where they are `.var`s bound to the evaluated `Nat`s).  This is the step
`noVar_k_rwAccBaseE` / `noVar_k_rwAddBaseE` certify syntactically: neither base mentions the inner
binder, so the substitution is stable across the loop. -/
theorem piece_applyNat_transport (bits gSep pieceLen q p : Nat) (f : Nat → Bool) :
    Circ.applyNat (("p", p) :: rwEnvOf bits gSep pieceLen q)
        (cRelocAdderB (.var "pieceLen") rwAccBaseE rwAddBaseE) f
      = Circ.applyNat
          (FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.rEnv pieceLen (q + p * pieceLen)
            (q + pieceCount bits gSep * pieceLen + p * (pieceLen + 1)))
          FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX f := rfl

/-- **★★★ THE REPLACEMENT LOWERING.**  Each carry-runway piece REPRESENTS the repo's verified
`relocatedAdderCircuit`, at every parameter and every piece index — accumulator band
`[q + p·pieceLen, q + (p+1)·pieceLen)`, addend band starting where the whole register ends. -/
theorem piece_represents (bits gSep pieceLen q p : Nat) :
    Represents (("p", p) :: rwEnvOf bits gSep pieceLen q)
      (cRelocAdderB (.var "pieceLen") rwAccBaseE rwAddBaseE)
      (relocatedAdderCircuit (q + p * pieceLen)
        (q + pieceCount bits gSep * pieceLen + p * (pieceLen + 1)) pieceLen) := by
  intro f
  rw [piece_applyNat_transport]
  exact FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocAdder_represents pieceLen
    (q + p * pieceLen) (q + pieceCount bits gSep * pieceLen + p * (pieceLen + 1)) f

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cAdderB_lit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cAdderB_expands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.adder_toGateB
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.noVar_k_rwAccBaseE
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.noVar_k_rwAddBaseE
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.cRelocAdderB_expands
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.relocX_is_cRelocAdderB
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.piece_applyNat_transport
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.piece_represents
