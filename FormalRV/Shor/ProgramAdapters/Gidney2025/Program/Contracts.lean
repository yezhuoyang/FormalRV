/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Contracts
  ─────────────────────────────────────────────────────────
  ★ TIER 1 — `Contract` INSTANTIATED AT THE `Circ` IR, for the Gidney-2025 parametric program.

  TIER 0 (`Spec.lean`) said what the LAYOUT is, with no circuit in sight.  This module is the
  boundary where that spec meets the frozen program: it turns a `LoopOneCfg` into the actual
  instantiated `Circ` term and states the obligations in `FormalRV.Contract` vocabulary.

  ## ★★★ THE ANTI-VACUITY GUARD — the reason this module exists rather than being inlined

  `Circ.wires` and `Circ.writeWires` (`GateLang.lean:705`, `:727`) both end in a catch-all
  `| _ => []` that **swallows `Circ.call`**.  Every gadget in `directGadgets` is built from `gc`,
  i.e. `Circ.call` (`Gidney2025Direct.lean:292`).  So a `confinedTo` / `typedWithin` / `SpaceBound`
  theorem stated about the RAW gadget body would be about a term with NO WIRES AT ALL, and would be
  true of any layout whatsoever.

  This is the same class of defect as the `hasCall = false` obligation that
  `ProgramAdapters/Gidney2025/Forall.lean` owes its mirrors (handoff Part II.1), and as the
  five phase defects that survived 53 passing `#guard`s.

  ⇒ So a tier-2 obligation must NOT be stated about the raw body.

  ## ★★★ AND INSTANTIATION IS NOT THE ANSWER EITHER — measured, not assumed

  The obvious fix is to state everything about `Circ.instantiate envD arrsD fuel … (call "gLoop1" …)`
  and discharge by `decide`.  **That does not work, and the failure is hard:** at the SMALLEST valid
  configuration (`numWin = 1`, `winW = 1`, dlog width 2) the kernel aborts with a stack overflow
  (Windows `0xC0000409`) inside the `decide`.  `Gidney2025Direct.lean`'s own header explains why —
  "`gLoop1` alone unrolls to ~1.24M AST nodes" — and it is exactly why that file contains only
  `#guard`s: `#guard` is `unsafe evalExpr`, a COMPILED evaluator, whereas `decide` must reduce in
  the KERNEL.

  ⇒ **This folder never instantiates.**  Every obligation is stated SYMBOLICALLY, on the parametric
  body, and composed.  That is also the owner's standing directive (`Shor/Program/` is a PARAMETRIC
  syntax; below PPM verify well-typedness / wiring / resource, not denotational equality) — the
  parametric route is not a workaround, it is the specified one.

  ## What replaces it: the CALLEE-INTERFACE obligation

  `gLoop1` is a `forRange` whose body is five `gc` calls.  Its wiring content is therefore not "which
  wires does this term mention" (the term mentions none) but **"is every ADDRESS it hands a callee
  inside the declared layout"** — which is precisely the precondition each callee's own wiring
  theorem consumes.  `AddressesInLayout` below is that obligation, and TIER 2 proves it from TIER 0
  alone: no circuit evaluation anywhere.

  ## What is a `Config` here

  The `Cfg` of the `Contract` vocabulary is the TIER-0 spec record, unchanged.  That is the whole
  point of the boundary: the obligations are indexed by the layout, not by the circuit, so a
  re-implementation of `gLoop1` changes `Impl` and leaves every statement below intact.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Layout
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Contract.Instances.CircSyntax

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Contracts

open FormalRV.Contract
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Spec

set_option autoImplicit false

/-! ## §1. The obligations, in `Contract` vocabulary — all SYMBOLIC -/

/-- The layout precondition, in the name a `Contract` consumer expects. -/
def Pre (c : LoopOneCfg) : Prop := c.Valid

end FormalRV.Shor.ProgramAdapters.Gidney2025.Contracts
