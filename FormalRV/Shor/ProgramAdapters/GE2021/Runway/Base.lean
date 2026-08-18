/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
  ───────────────────────────────────────────────
  SHARED SUPPORT (AST ONLY) for GE2021's carry-runway adder `gRunwayAdd`.

  ## Which obligation this discharges

  NONE.  This module holds the vocabulary every runway column needs — the base-symbolic Cuccaro
  bodies, the shipped circuit `rwAdder`, the parameter environment, and the four structural flags —
  and nothing that mentions a semantics, a cost model, or an obligation.

  ★ It is the ONLY module that names `FormalRV.Shor.Program.GE2021Paper.env`.  That edge is heavy
  (`GE2021Paper` pulls `GidneyWeld`, `Gidney2025PaperCost`, `WindowedComposedAt`, `RunwayLayout`,
  `WindowedCostModel`) and it is NOT removable: `rwAdder` is DEFINED as an expansion of the paper
  environment, which is exactly the anti-lookalike binding the certificate exists to make.  Keeping
  it in one 15-declaration file means a reader meets the heavy edge once.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Contract.*` — no obligation vocabulary.
  * `FormalRV.Shor.ProgramAdapters.Equiv` / `CircGateBridge` — no `toGate`, no `Represents`, no
    `noVar`; `noVar_k_rwBaseE` therefore lives in `Runway/Anchor.lean`, which does import `Equiv`.
  * `FormalRV.Arithmetic.AdderContract` — the runway column is indexed by `Unit` and `rwEnvOf`,
    not by `AddSite`; unlike the adder's layout column it needs no contract index type.

  Moved verbatim from `GE2021RunwayCertificate` §1–§2.
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## §1. The BASE-SYMBOLIC Cuccaro leaf

`Equiv.cMajBody` / `cUmaBody` / `cAdder` take a `Nat` base and inject it as `.lit q`.  Inside a
gadget loop the base is an EXPRESSION, so those do not apply.  These are the same three terms with
the base left as a `GExpr`; `Runway/Anchor.lean`'s `cAdderB_lit` and `cAdderB_expands` pin them to
the `Nat` versions and to the shipped library gadget, both by `rfl`. -/

/-- AST `majChain` body at a SYMBOLIC base `qE` (`MAJ s (s+1) (s+2)` with `s = qE + 2·k`). -/
def cMajBodyB (qE : GExpr) : Circ :=
  let s : GExpr := .add qE (.mul (.lit 2) (.var "k"))
  .seq (.CX (.add s (.lit 2)) (.add s (.lit 1)))
    (.seq (.CX (.add s (.lit 2)) s) (.CCX s (.add s (.lit 1)) (.add s (.lit 2))))

/-- AST `umaChainRev` body at a SYMBOLIC base `qE` (`UMA s (s+1) (s+2)` with `s = qE + 2·k`). -/
def cUmaBodyB (qE : GExpr) : Circ :=
  let s : GExpr := .add qE (.mul (.lit 2) (.var "k"))
  .seq (.CCX s (.add s (.lit 1)) (.add s (.lit 2)))
    (.seq (.CX (.add s (.lit 2)) s) (.CX s (.add s (.lit 1))))

/-- **The base-symbolic Cuccaro adder**: forward MAJ chain, then reverse UMA chain, with BOTH the
width and the base given as `GExpr`s. -/
def cAdderB (nE qE : GExpr) : Circ :=
  .forRangeH "k" (.lit 0) nE (cMajBodyB qE) ⨾ .forRangeDown "k" nE (cUmaBodyB qE)

/-! ## §2. The carry-runway adder's AST

★ The expansion is PARAMETER-INDEPENDENT.  `Circ.expand` produces ONE fixed AST regardless of
`(bits, gSep, pieceLen, q)` — only `toGate` / `wires` / `cost` consume the `VarEnv`.  So there is a
single `rwAdder : Circ`, and the parameters are quantified in the ENVIRONMENT, not in the circuit.
That is why `basisDefined` / `classicalFree` / `ctrlFree` / `hasCall` are ∀-parameter by `rfl`
(the `by decide` versions in `Runway/Config6.lean` were already parametric in disguise). -/

/-- GE2021's carry-runway adder, as the program actually ships it. -/
def rwAdder : Circ :=
  Circ.expand FormalRV.Shor.Program.GE2021Paper.env 6
    (.call "gRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen", .var "q"] MapExpr.idM)

/-- The environment carrying the four parameters. -/
def rwEnvOf (bits gSep pieceLen q : Nat) : VarEnv :=
  [("bits", bits), ("gSep", gSep), ("pieceLen", pieceLen), ("q", q)]

/-- `⌈bits / gSep⌉` — the number of carry-runway pieces. -/
def pieceCount (bits gSep : Nat) : Nat := (bits + gSep - 1) / gSep

/-- The piece-loop bound expression, `(bits + gSep - 1) / gSep` — the piece COUNT. -/
def rwHiE : GExpr :=
  .div (.sub (.add (.var "bits") (.var "gSep")) (.lit 1)) (.var "gSep")

/-- Piece `p`'s ACCUMULATOR base, `q + p·pieceLen` — the contiguous band `[q, q+pieceCount·pieceLen)`
is exactly `anc/estimate_costs.py:166`'s `reg_len`. -/
def rwAccBaseE : GExpr :=
  .add (.var "q") (.mul (.var "p") (.var "pieceLen"))

/-- Piece `p`'s ADDEND base, `q + pieceCount·pieceLen + p·(pieceLen+1)`; its carry-in is the extra
slot at `+pieceLen`. -/
def rwAddBaseE : GExpr :=
  .add (.add (.var "q") (.mul rwHiE (.var "pieceLen")))
       (.mul (.var "p") (.add (.var "pieceLen") (.lit 1)))

/-- AST `relocMajChain` body at SYMBOLIC width / accumulator / addend expressions. -/
def cRelocMajBodyB (nE accE addE : GExpr) : Circ :=
  .ite (.nonzero (.var "k"))
    (.seq (.CX (.add addE (.var "k")) (.add accE (.var "k")))
      (.seq (.CX (.add addE (.var "k")) (.add addE (.sub (.var "k") (.lit 1))))
        (.CCX (.add addE (.sub (.var "k") (.lit 1))) (.add accE (.var "k"))
              (.add addE (.var "k")))))
    (.seq (.CX addE accE)
      (.seq (.CX addE (.add addE nE)) (.CCX (.add addE nE) accE addE)))

/-- AST `relocUmaChainRev` body at SYMBOLIC width / accumulator / addend expressions. -/
def cRelocUmaBodyB (nE accE addE : GExpr) : Circ :=
  .ite (.nonzero (.sub (.sub nE (.lit 1)) (.var "k")))
    (.seq (.CCX (.add addE (.sub (.sub (.sub nE (.lit 1)) (.var "k")) (.lit 1)))
                (.add accE (.sub (.sub nE (.lit 1)) (.var "k")))
                (.add addE (.sub (.sub nE (.lit 1)) (.var "k"))))
      (.seq (.CX (.add addE (.sub (.sub nE (.lit 1)) (.var "k")))
                 (.add addE (.sub (.sub (.sub nE (.lit 1)) (.var "k")) (.lit 1))))
        (.CX (.add addE (.sub (.sub (.sub nE (.lit 1)) (.var "k")) (.lit 1)))
             (.add accE (.sub (.sub nE (.lit 1)) (.var "k"))))))
    (.seq (.CCX (.add addE nE) accE addE)
      (.seq (.CX addE (.add addE nE)) (.CX (.add addE nE) accE)))

/-- **The base-symbolic RELOCATED Cuccaro adder**: contiguous accumulator, contiguous addend. -/
def cRelocAdderB (nE accE addE : GExpr) : Circ :=
  .forRange "k" (.lit 0) nE (cRelocMajBodyB nE accE addE)
    ⨾ .forRange "k" (.lit 0) nE (cRelocUmaBodyB nE accE addE)

/-- **The shipped loop body IS the base-symbolic RELOCATED adder** — syntactically, at symbolic
parameters.  This is the step that `Equiv.cAdder` could not take. -/
theorem rwAdder_eq :
    rwAdder = .forRange "p" (.lit 0) rwHiE
                (cRelocAdderB (.var "pieceLen") rwAccBaseE rwAddBaseE) := rfl

theorem rwHiE_eval (bits gSep pieceLen q : Nat) :
    rwHiE.eval (rwEnvOf bits gSep pieceLen q) = pieceCount bits gSep := rfl

theorem rwAdder_basisDefined : rwAdder.basisDefined = true := rfl
theorem rwAdder_classicalFree : rwAdder.classicalFree = true := rfl
theorem rwAdder_ctrlFree : rwAdder.ctrlFree = true := rfl
theorem rwAdder_hasCall : rwAdder.hasCall = false := rfl

end FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwHiE_eval
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_basisDefined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_classicalFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_ctrlFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate.rwAdder_hasCall
