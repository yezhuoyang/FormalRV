/-
  FormalRV.Shor.ProgramAdapters.GE2021.Adder.Layout
  ────────────────────────────────────────────────
  OBLIGATION DISCHARGED: **`Contract.LayoutSafe`** (via `CircIR.confinedTo`) for GE2021's library
  Cuccaro adder, at EVERY width and base, with no `decide`.  Nothing else.

  ## What this module DELIBERATELY does not import

  * `GE2021/Adder/Functional.lean`, `GE2021/Adder/Workspace.lean`, `GE2021/Adder/Witness.lean` —
    "the layout consumer imports no correctness proof", which is the docstring's own claim and now
    also the module graph's.
  * `FormalRV.Shor.Program.GE2021Paper`.
  * `FormalRV.Contract.Instances.CircIR` — the `Circ` SEMANTICS.  A footprint claim is a property
    of the emitted term, so it imports the SYNTAX tier (`CircSyntax`) and stops there.  The
    predicate is still spelled `CircIR.confinedTo`: both files share one namespace.

  ## What it still HAS to import, and why (reported, not hidden)

  * `FormalRV.Arithmetic.AdderContract` — the family is indexed by `AddSite`, which is the
    FUNCTIONAL contract's call-site record; `libAdder_confined` reads `c.n` and `c.q`.  Giving
    `AddSite` a site-only module below `AdderContract` would remove this edge, but that is new
    code, not a re-homing.
  * `FormalRV.Shor.ProgramAdapters.Equiv` — the two `simp only [cMajBody, …]` / `[cUmaBody, …]`
    steps unfold `Equiv`'s ASTs and the anti-lookalike rewrite lands on `Equiv.cAdder`.  The
    runway's layout column has an `Equiv`-free clone (`Runway/Base.lean`'s `cMajBodyB`/`cUmaBodyB`)
    and needs no such edge; transplanting the adder onto it would mean RESTATING the bodies, i.e.
    new text, so it is left as a follow-up.

  Moved verbatim from `GE2021AdderCertificate` §3b.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Anchor
import FormalRV.Shor.ProgramAdapters.Equiv
import FormalRV.Arithmetic.AdderContract
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets arrs)
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.ProgramAdapters.Equiv
open FormalRV.Contract
open FormalRV.Arithmetic.AdderContract

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## THE LAYOUT COLUMN — at ALL parameters, with no `decide`

★ This is the payoff of Task 0 and of the `forRange`/`forRangeH`/`forRangeDown` rules in `CircIR`.

The adder's footprint claim is proved for EVERY width and base by descending through the two loops
on the PARAMETRIC circuit — not by evaluating an instantiated one.  That matters because evaluation
does not scale: measured at the GE2021 toy parameters, `gRunwayAdd` (112 wire touches) and
`gLaRunwayAt` (278) `decide` at the default kernel stack, the composed fold `gModExpRwLoaded` (2364)
needs a ~1 GB stack, and the paper's RSA-2048 instance is ~2.7·10⁹ gates.  A layout column built on
`decide` would stop before it reached the object anyone cares about; this one does not. -/

/-- **The adder occupies exactly its declared block `[q, q + 2n + 1)`** — every wire it touches, at
every width and base.  `span` in the `Adder` interface is `fun n => 2 * n + 1`, so this is the
program-side confirmation of the interface's own extent claim. -/
theorem libAdder_confined (env : VarEnv) (aenv : ArrEnv) (c : AddSite) :
    CircIR.confinedTo env aenv (fun c : AddSite => c.q) (fun c => c.q + 2 * c.n + 1) c
      (libAdder c) := by
  show CircIR.confinedTo _ _ _ _ c (Circ.expand gidneyGadgets 3 _)
  rw [cuccaroAdder_expands]
  apply CircIR.confinedTo_seq
  · apply CircIR.confinedTo_forRangeH
    intro k hk w hw
    simp only [cMajBody, Circ.wires, GExpr.eval, List.find?, beq_self_eq_true,
      Option.map_some, Option.getD_some, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hw hk ⊢
    omega
  · apply CircIR.confinedTo_forRangeDown
    intro k hk w hw
    simp only [cUmaBody, Circ.wires, GExpr.eval, List.find?, beq_self_eq_true,
      Option.map_some, Option.getD_some, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hw hk ⊢
    omega

/-- **`LayoutSafe` for the confinement predicate**, at the weakest precondition: the footprint claim
holds unconditionally, so `Pre` is `True`.  Making that explicit is the point of keeping layout
separate from semantics — the layout consumer imports no correctness proof. -/
theorem libAdder_layoutSafe_confined (env : VarEnv) (aenv : ArrEnv) :
    LayoutSafe (CircIR.confinedTo env aenv (fun c : AddSite => c.q)
      (fun c => c.q + 2 * c.n + 1)) (fun _ => True) libAdder :=
  fun c _ => libAdder_confined env aenv c

end FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.libAdder_confined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021AdderCertificate.libAdder_layoutSafe_confined
