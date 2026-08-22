/-
  FormalRV.QParamSpec.CorpusPrimer — ★★★★★ **THE DESIGN CORPUS, BOUND TO LEAN.**

  ⚠⚠ **NOTHING HAD EVER READ `FormalRV/QParamSpec/QParam/*.prog`.**  Measured 2026-08-22:
  `grep qparmspec_def … QParam/` returned one docstring and no call site.  The corpus was 8 files,
  110 spec blocks and 141 gadget headers that no proof and no `#guard` had ever opened — the
  `a-green-module-can-be-dead-only-a-consumer-reveals-it` shape, at corpus scale.

  It could not be read, either: the PROGRAM half was refused by `Parser.lean` in all six exercise
  files, because that reader implemented a dialect older than `00_GRAMMAR.md`.  Fourteen fixes on
  2026-08-22 closed the gap — `≤`/`≥` (`:540`), named `program <name>[…]` (`:518`), a bare call as
  the identity placement (`:623-625`), `↦` (`:540`), `≠` (`:540`), wrapped `requires` continuations,
  paren-aware comma splitting, `//` floor division (§1), `use` header merging, accumulating
  `params`, and library files with no `program` section.

  ★ THIS FILE IS THE CONSUMER.  Each binding below is a constant DEFINED BY PARSING the corpus, so
  a theorem about it is a theorem about what the file says.  `01_primer.prog` is the shared-cell
  library `00_GRAMMAR.md` names — `10_DJ` `use`s it, and `MAJ`/`qubitSwap`/`nparH` recur verbatim in
  `50_Shor` — so it is where binding starts.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamMeaning

namespace FormalRV.QParamSpec.CorpusPrimer

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §1 THE PROGRAM HALF — the corpus's gadgets, as `GadgetDef`s

⚠ `prog_env`, not `prog_def`: `01_primer.prog` is a LIBRARY — it declares twelve gadgets and no
`program` section, which `00_GRAMMAR.md` explicitly sanctions ("Shared cells belong in
`01_primer.prog`, which every other file `use`s"). `prog_def` would have nothing to name. -/

prog_env primerGadgets from "FormalRV/QParamSpec/QParam/01_primer.prog"

/-! ## §2 THE SPEC HALF — the corpus's blocks, as `SpecBlock`s

Read by `qparmspec_def` through `QParamParser`, which resolves the `define` table (`bit`, `delta`,
`popCountBelow`, `maj3`, `hIter`, `djF`) that the program reader deliberately does not read. -/

qparmspec_def probeReq  from "FormalRV/QParamSpec/QParam/01_primer.prog" for "probe"
qparmspec_defs primerDefs from "FormalRV/QParamSpec/QParam/01_primer.prog"

/-! ## §3 ★★★ THE FIRST PINS — the corpus is really what these constants say

`rfl`, so a drifting `.prog` moves these and not merely a comment. -/

/-- ★★★ **`probe`'s BODY IS `CX(0,1)` — from the FILE, not from a Lean `def`.**

`00_GRAMMAR.md`'s primer writes `gadget probe[q: 2](): CX(0, 1)`, and `primerGadgets` is the
`prog_env` PARSE of that file, so this `rfl` says the corpus term and the Lean term are one object.
Edit the `.prog` and this line moves. -/
theorem probe_body :
    (primerGadgets.find? (fun d => d.name == "probe")).map GadgetDef.body
      = some (Circ.CX (.lit 0) (.lit 1)) := rfl

/-! ### §3b THE SPEC SIDE, PINNED THE SAME WAY

Each of these is `rfl` against the `qparmspec_def` constant, so it states what the FILE says.  They
are the shape the proof of `probe` has to hit, fixed before the proof is attempted — a proof written
against a remembered shape is a proof of the wrong thing. -/

/-- `probe` opens with `∀ u < 2 . ∀ v < 2 .`, and BOTH binders are carried.

⚠ This is the fact that was silently false until 2026-08-22: `specTriple` ignored `binders`, so the
block MEANT only its `u = v = 0` instance.  60 of the corpus's 75 blocks open with a binder. -/
theorem probe_binders :
    probeReq.binders = [("u", some (.lit 2)), ("v", some (.lit 2))] := rfl

/-- The precondition is `1 < dim` — the only thing the cell needs. -/
theorem probe_requires :
    probeReq.requires = SProp'.cmp .lt (.lit 1) (.var "dim") := rfl

/-- ★★★ **`assumes` IS `|u⟩_q[0] ⊗ |v⟩_q[1]`** — a TENSOR of two single-wire `ketE` writers. -/
theorem probe_assumes :
    probeReq.assumes
      = some { ket := .w (.tensor (.ketE (.var "u") (.one .q (.lit 0)))
                                  (.ketE (.var "v") (.one .q (.lit 1)))) } := rfl

/-- ★★★ **`ensures` IS `|u⟩_q[0] ⊗ |u ⊕ v⟩_q[1]`** — the CNOT's basis action, as the file writes it.

★ It is a bare WRITER, so `specTriple` takes the `satisfiesWriter` branch: the obligation is that
the output state is STABILISED by this band's projector, and `satisfiesWriter_of_support` reduces
that to one-sided support plus Hermiticity. -/
theorem probe_ensures :
    probeReq.ensures
      = some { ket := .w (.tensor (.ketE (.var "u") (.one .q (.lit 0)))
                                  (.ketE (.xor (.var "u") (.var "v")) (.one .q (.lit 1)))) } := rfl

/-- …and therefore the `ensures` really is a writer, so the branch above is the one that fires. -/
theorem probe_ensures_is_a_writer :
    (probeReq.ensures.bind FormalRV.QParamSpec.QParamSpec.Meaning.Assertion.asWriter).isSome = true :=
  rfl

/-! ## §4 ★★★★★★ THE JOIN TO THE OLD DESIGN — corpus `Circ` ⟶ `elabAt` ⟶ `BaseCom`

⚠⚠ **`specTriple` TAKES A `BaseCom dim`, AND THE CORPUS GIVES A `Circ`.**  Every corpus proof has to
cross that join, and it is the SAME join the shipped lanes cross (`DJ.djOracle_lower_eq` is the
model): elaborate the parametric term against its `GadgetEnv`, then lower the ground result.

★ Pinned here rather than assumed, because both halves can fail silently: `elabAt` returns a `Circ`
whatever happens (a stuck `.call` is still a `Circ`), and `toBaseCom` returns an `Option` whose
`none` a lane could carry unnoticed — `tobaseCom-refuses-call-transport-vacuous` is that shape.

★ MEASURED (`#eval`, before writing this): `elabAt primerGadgets [] 8 [] (call "probe" [] id)`
reduces to `Circ.CX (.lit 0) (.lit 1)` and `isGround` is `true`. -/

/-- ★★★ **THE CORPUS'S `probe`, ELABORATED, IS `CX(0,1)` — GROUND.**  `rfl`: the gadget environment
    is the `prog_env` parse, so this says the FILE's cell inlines to that term. -/
theorem probe_elab (env : VarEnv) :
    FormalRV.QParam.elabAt primerGadgets [] 8 env (Circ.call "probe" [] MapExpr.idM)
      = Circ.CX (.lit 0) (.lit 1) := rfl

/-- ★★★★★ **…AND IT LOWERS.**  The `Option` is `some`, so the obligation is about a REAL circuit —
    the anti-vacuity `LoweringCert` D1 exists to force. -/
theorem probe_lower (dim : Nat) (env : VarEnv) (off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] 8 env
        (Circ.call "probe" [] MapExpr.idM)).toBaseCom [] dim env off
      = some (Com.embedU (BaseUCom.CNOT (off + 0) (off + 1))) := rfl


end FormalRV.QParamSpec.CorpusPrimer
