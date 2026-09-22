/-
  FormalRV.Shor.ProgramAdapters.GE2021.Coset.Bodies
  ─────────────────────────────────────────────────
  SYNTAX tier.  SHARED SUPPORT for the whole COSET-PREPARATION arm: every gadget's AST at `GExpr`
  parameters, the `rfl` anchor binding it to the frozen library, and the structural Bool facts.
  **Discharges NO obligation.**

  ## Why this module exists — the hierarchy, applied

  `Coset/Anchor.lean` (written earlier this session) fused three obligations: the ASTs, the
  cross-IR lowering, and a resource corollary.  That is exactly the shape `Contract/README.md`
  names as the failure mode — "if a gadget's certificates live in ONE module, that module sits at
  the maximum of its categories' tiers and drags every consumer up with it" — and it is why
  `GE2021/Adder/Layout.lean` is the plan's ANTI-template.  A layout or cost column for these
  gadgets would have had to import the `Circ → Gate` bridge to reach an AST.

  So the ASTs live here, at SYNTAX, with nothing above them.  `Anchor` (cross-IR), `Cost`
  (resource), `Layout` (wiring), `Functional` (semantics) and `Workspace` (ancilla) each import
  this and each other's obligations not at all.

  ## The EASIEST obligation, done first and on its own

  Everything in this file is `rfl`.  That is the point: well-typedness and library-identity are the
  cheapest obligations, every other column depends on them, and mixing them into a semantics proof
  is what makes a semantics proof unreviewable.  §3's Bool facts are the side conditions that
  `CircGateBridge.applyNat_eq_of_toGate_eq`, `CircEGateBridge.denote_eq_toEGate` and every cost
  rule ask for — proved once, here, rather than re-`rfl`'d at each use.

  ## ⚠ Two structural facts a consumer MUST read

  1. **Seven of these gadgets have `hasCall = true`** (§3b).  `Circ.wires` has no `.call` arm and
     `Circ.costN? .call = none`, so a layout or cost theorem about them, taken literally, is a
     true theorem about the identity circuit.  Recorded per gadget as a Prop.
  2. **`hadamards` has `basisDefined = false`** (§3c), and therefore so does `cosetPrepFromZero`.
     `Circ.toGate` sends `.H ⇒ .I`, `Circ.denote` leaves the state unchanged, `toEGate` gives
     `base .I`.  A `Represents`/`FunctionalCorrect` for the coset prep on any of those three rails
     is a theorem about a circuit with **no Hadamards**.  `Circ.toBaseCom` is the only H-faithful
     route.  Stated as a Prop so nobody discovers it by proving something vacuous.
-/
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021CosetBodies

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)

set_option autoImplicit false

/-! ## §1. The LEAVES — loops of one gate, no `call` -/

/-- `hadamards base n` — the coset prep's superposition step. -/
def hadamardsBody (baseE nE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) nE (Circ.H (.add baseE (.var "i")))

/-- `cxCascade n cStride cBase tStride tBase` — a strided CX cascade; `accYSwapG`'s only leaf. -/
def cxCascadeBody (nE cStrideE cBaseE tStrideE tBaseE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) nE
    (Circ.CX (.add cBaseE (.mul cStrideE (.var "i")))
             (.add tBaseE (.mul tStrideE (.var "i"))))

/-- `cuccaroMAJ a b c`. -/
def majBody (aE bE cE : GExpr) : Circ :=
  Circ.seq (Circ.CX cE bE) (Circ.seq (Circ.CX cE aE) (Circ.CCX aE bE cE))

/-- `cuccaroUMA a b c`. -/
def umaBody (aE bE cE : GExpr) : Circ :=
  Circ.seq (Circ.CCX aE bE cE) (Circ.seq (Circ.CX cE aE) (Circ.CX aE bE))

/-- `cPrepConst addBase c n` — unconditional constant load. -/
def prepConstBody (addBaseE cE nE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) nE
    (Circ.ite (GPred.testBit cE (.var "i")) (Circ.X (.add addBaseE (.var "i"))) Circ.skip)

/-- `cPrepMasked ctrlIdx addBase c n` — the same, gated by a control wire. -/
def prepMaskedBody (ctrlIdxE addBaseE cE nE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) nE
    (Circ.ite (GPred.testBit cE (.var "i"))
      (Circ.CX ctrlIdxE (.add addBaseE (.var "i"))) Circ.skip)

/-! ## §2. The COMPOSITES — bodies built from `Circ.call`s

Each is transcribed at `GExpr` parameters, following `Runway/Base.lean`'s idiom, so a call site
passing compound arguments instantiates by application.  Loop binders stay as `.var`. -/

/-- `relocMajChain n accBase addBase` — the relocated MAJ chain, with its `k = 0` special case. -/
def relocMajBody (nE accBaseE addBaseE : GExpr) : Circ :=
  Circ.forRange "k" (.lit 0) nE
    (Circ.ite (GPred.nonzero (.var "k"))
      (Circ.call "cuccaroMAJ"
        [.add addBaseE (.sub (.var "k") (.lit 1)), .add accBaseE (.var "k"),
         .add addBaseE (.var "k")] MapExpr.idM)
      (Circ.call "cuccaroMAJ" [.add addBaseE nE, accBaseE, addBaseE] MapExpr.idM))

/-- `relocUmaChainRev n accBase addBase` — descent HAND-ENCODED as `n-1-k` over a plain `forRange`.

⚠ This spelling is plan item 12's blocker: the repo's own chain recurses tail-first
(`cuccaro_uma_chain_reverse`), so neither `Equiv.toGate_forRangeH` nor `toGate_forRangeDown`
applies to it.  Transcribed as shipped. -/
def relocUmaBody (nE accBaseE addBaseE : GExpr) : Circ :=
  Circ.forRange "k" (.lit 0) nE
    (Circ.ite (GPred.nonzero (.sub (.sub nE (.lit 1)) (.var "k")))
      (Circ.call "cuccaroUMA"
        [.add addBaseE (.sub (.sub (.sub nE (.lit 1)) (.var "k")) (.lit 1)),
         .add accBaseE (.sub (.sub nE (.lit 1)) (.var "k")),
         .add addBaseE (.sub (.sub nE (.lit 1)) (.var "k"))] MapExpr.idM)
      (Circ.call "cuccaroUMA" [.add addBaseE nE, accBaseE, addBaseE] MapExpr.idM))

/-- `relocAdder n accBase addBase`. -/
def relocAdderBody (nE accBaseE addBaseE : GExpr) : Circ :=
  Circ.seq (Circ.call "relocMajChain" [nE, accBaseE, addBaseE] MapExpr.idM)
           (Circ.call "relocUmaChainRev" [nE, accBaseE, addBaseE] MapExpr.idM)

/-! ### The INTERLEAVED Cuccaro family

⚠ These three were the ONLY reachable gadgets of the ideal-QFT program with no body anchor: their
specs in `IdealQFT/CertInstances.lean` (`cuccaroAdder_is_maj_then_uma`,
`cuccaroMajChain_value_discharged`, …) are stated either about a LOCAL body or about `bodyCalls`,
which pins the callee LIST but not the loop shape, the binder or the index arithmetic.  Since
`gRunwayAdd → cuccaroAdder` is on the live path, that left a real transcription gap (V5).

⚠ THE LOOP CONSTRUCTORS ARE LOAD-BEARING AND DIFFER BETWEEN THE TWO CHAINS.  `cuccaroMajChain` is
`forRangeH` (head-first) and `cuccaroUmaChainRev` is `forRangeDown` (descending) — matching the
repo's `cuccaro_maj_chain` / `cuccaro_uma_chain_reverse` recursion shapes, which is what makes
`Equiv.adder_toGate` apply verbatim (`GidneyPrograms.lean:573-590` records the reasoning).  A
transcription that used plain `forRange` for both would still typecheck and would still be a
`Circ`, but the anchors below would FAIL by `rfl` — which is exactly their job. -/

/-- `cuccaroMajChain n q` — MAJ on the triple at `q+2k`, ascending, HEAD-FIRST. -/
def cuccaroMajChainBody (nE qE : GExpr) : Circ :=
  Circ.forRangeH "k" (.lit 0) nE
    (Circ.call "cuccaroMAJ"
      [ .add qE (.mul (.lit 2) (.var "k"))
      , .add (.add qE (.mul (.lit 2) (.var "k"))) (.lit 1)
      , .add (.add qE (.mul (.lit 2) (.var "k"))) (.lit 2) ] MapExpr.idM)

/-- `cuccaroUmaChainRev n q` — UMA on the same triples, DESCENDING `k` via `forRangeDown`. -/
def cuccaroUmaChainRevBody (nE qE : GExpr) : Circ :=
  Circ.forRangeDown "k" nE
    (Circ.call "cuccaroUMA"
      [ .add qE (.mul (.lit 2) (.var "k"))
      , .add (.add qE (.mul (.lit 2) (.var "k"))) (.lit 1)
      , .add (.add qE (.mul (.lit 2) (.var "k"))) (.lit 2) ] MapExpr.idM)

/-- `cuccaroAdder n q` — forward MAJ chain, then reverse UMA chain. -/
def cuccaroAdderBody (nE qE : GExpr) : Circ :=
  Circ.seq (Circ.call "cuccaroMajChain" [nE, qE] MapExpr.idM)
           (Circ.call "cuccaroUmaChainRev" [nE, qE] MapExpr.idM)

/-- `accYSwapG bits aBase aStride yBase yStride` — three CX cascades transposing two registers. -/
def accYSwapBody (bitsE aBaseE aStrideE yBaseE yStrideE : GExpr) : Circ :=
  Circ.seq (Circ.call "cxCascade" [bitsE, aStrideE, aBaseE, yStrideE, yBaseE] MapExpr.idM)
    (Circ.seq (Circ.call "cxCascade" [bitsE, yStrideE, yBaseE, aStrideE, aBaseE] MapExpr.idM)
      (Circ.call "cxCascade" [bitsE, aStrideE, aBaseE, yStrideE, yBaseE] MapExpr.idM))

/-- `addConstInto bits c accBase addBase` — load ; relocated add ; unload. -/
def addConstIntoBody (bitsE cE accBaseE addBaseE : GExpr) : Circ :=
  Circ.seq (Circ.call "cPrepConst" [addBaseE, cE, bitsE] MapExpr.idM)
    (Circ.seq (Circ.call "relocAdder" [bitsE, accBaseE, addBaseE] MapExpr.idM)
      (Circ.call "cPrepConst" [addBaseE, cE, bitsE] MapExpr.idM))

/-- `ctrlAddConst bits c ctrlIdx accBase addBase` — the masked twin. -/
def ctrlAddConstBody (bitsE cE ctrlIdxE accBaseE addBaseE : GExpr) : Circ :=
  Circ.seq (Circ.call "cPrepMasked" [ctrlIdxE, addBaseE, cE, bitsE] MapExpr.idM)
    (Circ.seq (Circ.call "relocAdder" [bitsE, accBaseE, addBaseE] MapExpr.idM)
      (Circ.call "cPrepMasked" [ctrlIdxE, addBaseE, cE, bitsE] MapExpr.idM))

/-- `mulAccConst bits c srcBase accBase addBase` — shift-and-add over the source bits. -/
def mulAccConstBody (bitsE cE srcBaseE accBaseE addBaseE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) bitsE
    (Circ.call "ctrlAddConst"
      [bitsE, .mod (.mul cE (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) bitsE),
       .add srcBaseE (.var "i"), accBaseE, addBaseE] MapExpr.idM)

/-- `mulInPlaceConst bits c cinv regBase accBase addBase` — compute ; swap ; uncompute. -/
def mulInPlaceBody (bitsE cE cinvE regBaseE accBaseE addBaseE : GExpr) : Circ :=
  Circ.seq (Circ.call "mulAccConst" [bitsE, cE, regBaseE, accBaseE, addBaseE] MapExpr.idM)
    (Circ.seq (Circ.call "accYSwapG" [bitsE, regBaseE, .lit 1, accBaseE, .lit 1] MapExpr.idM)
      (Circ.call "mulAccConst"
        [bitsE, .mod (.sub (.pow (.lit 2) bitsE) cinvE) (.pow (.lit 2) bitsE),
         regBaseE, accBaseE, addBaseE] MapExpr.idM))

/-- `cosetPrepFromZero bits cm N Ninv k regBase accBase addBase` — the arm's capstone gadget. -/
def cosetPrepBody (bitsE cmE nE ninvE kE regBaseE accBaseE addBaseE : GExpr) : Circ :=
  Circ.seq (Circ.call "hadamards" [regBaseE, cmE] MapExpr.idM)
    (Circ.seq (Circ.call "mulInPlaceConst" [bitsE, nE, ninvE, regBaseE, accBaseE, addBaseE] MapExpr.idM)
      (Circ.call "addConstInto" [bitsE, kE, regBaseE, addBaseE] MapExpr.idM))

/-! ## §3. ★ THE ANCHORS — each body, at the bare parameter names, IS the frozen library's entry

Every one is `rfl`.  Editing a gadget breaks the corresponding line by `rfl` failure, which is the
binding check: every column above this module is about the shipped program, not a copy of it. -/

private def lib (nm : String) : Option Circ := (gidneyGadgets.find nm).map (·.body)

theorem hadamards_is_library :
    lib "hadamards" = some (hadamardsBody (.var "base") (.var "n")) := rfl

theorem cxCascade_is_library :
    lib "cxCascade" = some (cxCascadeBody (.var "n") (.var "cStride") (.var "cBase")
      (.var "tStride") (.var "tBase")) := rfl

theorem majBody_is_library :
    lib "cuccaroMAJ" = some (majBody (.var "a") (.var "b") (.var "c")) := rfl

theorem umaBody_is_library :
    lib "cuccaroUMA" = some (umaBody (.var "a") (.var "b") (.var "c")) := rfl

/-! ### The three anchors that were missing

These close the last transcription gap in the ideal-QFT program's reachable set: with them, all 33
reachable gadgets have a body tied to the shipped library by `rfl`. -/

theorem cuccaroMajChainBody_is_library :
    lib "cuccaroMajChain" = some (cuccaroMajChainBody (.var "n") (.var "q")) := rfl

theorem cuccaroUmaChainRevBody_is_library :
    lib "cuccaroUmaChainRev" = some (cuccaroUmaChainRevBody (.var "n") (.var "q")) := rfl

theorem cuccaroAdderBody_is_library :
    lib "cuccaroAdder" = some (cuccaroAdderBody (.var "n") (.var "q")) := rfl

theorem prepConstBody_is_library :
    lib "cPrepConst" = some (prepConstBody (.var "addBase") (.var "c") (.var "n")) := rfl

theorem prepMaskedBody_is_library :
    lib "cPrepMasked"
      = some (prepMaskedBody (.var "ctrlIdx") (.var "addBase") (.var "c") (.var "n")) := rfl

theorem relocMajBody_is_library :
    lib "relocMajChain"
      = some (relocMajBody (.var "n") (.var "accBase") (.var "addBase")) := rfl

theorem relocUmaBody_is_library :
    lib "relocUmaChainRev"
      = some (relocUmaBody (.var "n") (.var "accBase") (.var "addBase")) := rfl

theorem relocAdderBody_is_library :
    lib "relocAdder"
      = some (relocAdderBody (.var "n") (.var "accBase") (.var "addBase")) := rfl

theorem accYSwapBody_is_library :
    lib "accYSwapG" = some (accYSwapBody (.var "bits") (.var "aBase") (.var "aStride")
      (.var "yBase") (.var "yStride")) := rfl

theorem addConstIntoBody_is_library :
    lib "addConstInto"
      = some (addConstIntoBody (.var "bits") (.var "c") (.var "accBase") (.var "addBase")) := rfl

theorem ctrlAddConstBody_is_library :
    lib "ctrlAddConst"
      = some (ctrlAddConstBody (.var "bits") (.var "c") (.var "ctrlIdx") (.var "accBase")
          (.var "addBase")) := rfl

theorem mulAccConstBody_is_library :
    lib "mulAccConst"
      = some (mulAccConstBody (.var "bits") (.var "c") (.var "srcBase") (.var "accBase")
          (.var "addBase")) := rfl

theorem mulInPlaceBody_is_library :
    lib "mulInPlaceConst"
      = some (mulInPlaceBody (.var "bits") (.var "c") (.var "cinv") (.var "regBase")
          (.var "accBase") (.var "addBase")) := rfl

theorem cosetPrepBody_is_library :
    lib "cosetPrepFromZero"
      = some (cosetPrepBody (.var "bits") (.var "cm") (.var "N") (.var "Ninv") (.var "k")
          (.var "regBase") (.var "accBase") (.var "addBase")) := rfl

/-! ## §3a. WELL-TYPEDNESS for the leaves — the side conditions every other column needs

`applyNat_eq_of_toGate_eq` wants `basisDefined ∧ classicalFree ∧ ctrlFree`; the cost rules want
`hasCall = false`.  Proved once here, ∀-parameter by `rfl` (the flags never read a `GExpr`). -/

theorem cxCascadeBody_flags (nE cStrideE cBaseE tStrideE tBaseE : GExpr) :
    (cxCascadeBody nE cStrideE cBaseE tStrideE tBaseE).basisDefined = true
      ∧ (cxCascadeBody nE cStrideE cBaseE tStrideE tBaseE).classicalFree = true
      ∧ (cxCascadeBody nE cStrideE cBaseE tStrideE tBaseE).ctrlFree = true
      ∧ (cxCascadeBody nE cStrideE cBaseE tStrideE tBaseE).hasCall = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem majBody_flags (aE bE cE : GExpr) :
    (majBody aE bE cE).basisDefined = true ∧ (majBody aE bE cE).classicalFree = true
      ∧ (majBody aE bE cE).ctrlFree = true ∧ (majBody aE bE cE).hasCall = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem umaBody_flags (aE bE cE : GExpr) :
    (umaBody aE bE cE).basisDefined = true ∧ (umaBody aE bE cE).classicalFree = true
      ∧ (umaBody aE bE cE).ctrlFree = true ∧ (umaBody aE bE cE).hasCall = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem prepConstBody_flags (addBaseE cE nE : GExpr) :
    (prepConstBody addBaseE cE nE).basisDefined = true
      ∧ (prepConstBody addBaseE cE nE).classicalFree = true
      ∧ (prepConstBody addBaseE cE nE).ctrlFree = true
      ∧ (prepConstBody addBaseE cE nE).hasCall = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem prepMaskedBody_flags (ctrlIdxE addBaseE cE nE : GExpr) :
    (prepMaskedBody ctrlIdxE addBaseE cE nE).basisDefined = true
      ∧ (prepMaskedBody ctrlIdxE addBaseE cE nE).classicalFree = true
      ∧ (prepMaskedBody ctrlIdxE addBaseE cE nE).ctrlFree = true
      ∧ (prepMaskedBody ctrlIdxE addBaseE cE nE).hasCall = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §3b. ⚠ THE `.call` OBLIGATION — seven gadgets need it, stated per gadget

`Circ.wires` has no `.call` arm (`GateLang.lean:723`) and `Circ.costN? .call = none` (`:1085`), so
a footprint or cost theorem about any term below, taken literally, describes the identity circuit.
Every consumer must instantiate first and pair its claim with an inlined-ness fact. -/

theorem relocMajBody_hasCall (nE accBaseE addBaseE : GExpr) :
    (relocMajBody nE accBaseE addBaseE).hasCall = true := rfl

theorem relocUmaBody_hasCall (nE accBaseE addBaseE : GExpr) :
    (relocUmaBody nE accBaseE addBaseE).hasCall = true := rfl

theorem relocAdderBody_hasCall (nE accBaseE addBaseE : GExpr) :
    (relocAdderBody nE accBaseE addBaseE).hasCall = true := rfl

theorem accYSwapBody_hasCall (bitsE aBaseE aStrideE yBaseE yStrideE : GExpr) :
    (accYSwapBody bitsE aBaseE aStrideE yBaseE yStrideE).hasCall = true := rfl

theorem cuccaroMajChainBody_hasCall (nE qE : GExpr) :
    (cuccaroMajChainBody nE qE).hasCall = true := rfl

theorem cuccaroUmaChainRevBody_hasCall (nE qE : GExpr) :
    (cuccaroUmaChainRevBody nE qE).hasCall = true := rfl

theorem cuccaroAdderBody_hasCall (nE qE : GExpr) :
    (cuccaroAdderBody nE qE).hasCall = true := rfl

/-! ### ⚠ ATTRIBUTABLE CONTROLS for the three new anchors

An anchor that would hold of a differently-shaped transcription pins nothing.  These exhibit the
two edits most likely to be made by a careless transcriber — collapsing `forRangeH`/`forRangeDown`
to the plain `forRange` — and show the resulting term is a DIFFERENT `Circ`, so the `rfl` anchors
above genuinely reject it.  (Constructor disjointness; `Circ` is a plain inductive.) -/

theorem cuccaroMajChainBody_is_not_plain_forRange (nE qE : GExpr) :
    cuccaroMajChainBody nE qE
      ≠ Circ.forRange "k" (.lit 0) nE
          (Circ.call "cuccaroMAJ"
            [ .add qE (.mul (.lit 2) (.var "k"))
            , .add (.add qE (.mul (.lit 2) (.var "k"))) (.lit 1)
            , .add (.add qE (.mul (.lit 2) (.var "k"))) (.lit 2) ] MapExpr.idM) :=
  fun h => Circ.noConfusion h

theorem cuccaroUmaChainRevBody_is_not_plain_forRange (nE qE : GExpr) :
    cuccaroUmaChainRevBody nE qE
      ≠ Circ.forRange "k" (.lit 0) nE
          (Circ.call "cuccaroUMA"
            [ .add qE (.mul (.lit 2) (.var "k"))
            , .add (.add qE (.mul (.lit 2) (.var "k"))) (.lit 1)
            , .add (.add qE (.mul (.lit 2) (.var "k"))) (.lit 2) ] MapExpr.idM) :=
  fun h => Circ.noConfusion h

/-- …and the two chains are not each other's loop shape: the MAJ chain is head-first, the UMA chain
descending.  This is the distinction `Equiv.adder_toGate` depends on. -/
theorem cuccaro_chains_use_different_loop_forms (nE qE : GExpr) :
    (∃ lo hi b, cuccaroMajChainBody nE qE = Circ.forRangeH "k" lo hi b)
      ∧ (∃ hi b, cuccaroUmaChainRevBody nE qE = Circ.forRangeDown "k" hi b) :=
  ⟨⟨_, _, _, rfl⟩, ⟨_, _, rfl⟩⟩

theorem addConstIntoBody_hasCall (bitsE cE accBaseE addBaseE : GExpr) :
    (addConstIntoBody bitsE cE accBaseE addBaseE).hasCall = true := rfl

theorem ctrlAddConstBody_hasCall (bitsE cE ctrlIdxE accBaseE addBaseE : GExpr) :
    (ctrlAddConstBody bitsE cE ctrlIdxE accBaseE addBaseE).hasCall = true := rfl

theorem mulInPlaceBody_hasCall (bitsE cE cinvE regBaseE accBaseE addBaseE : GExpr) :
    (mulInPlaceBody bitsE cE cinvE regBaseE accBaseE addBaseE).hasCall = true := rfl

theorem cosetPrepBody_hasCall (bitsE cmE nE ninvE kE regBaseE accBaseE addBaseE : GExpr) :
    (cosetPrepBody bitsE cmE nE ninvE kE regBaseE accBaseE addBaseE).hasCall = true := rfl

/-- …and the cost really is `none`, which is the trap's operative form. -/
theorem relocAdderBody_cost_none (env : VarEnv) (aenv : ArrEnv) (nE accBaseE addBaseE : GExpr) :
    (relocAdderBody nE accBaseE addBaseE).costN? 0 env aenv = none := rfl

/-- …and the wire list really is empty. -/
theorem relocAdderBody_wires_nil (env : VarEnv) (aenv : ArrEnv) (nE accBaseE addBaseE : GExpr) :
    (relocAdderBody nE accBaseE addBaseE).wires env aenv = [] := rfl

/-! ## §3c. ⚠ THE H-ERASURE OBLIGATION — `hadamards`, and therefore the whole coset prep

`basisDefined` is FALSE for `hadamards`.  That is not a defect of this module: `Circ.toGate` sends
`.H ⇒ .I` (`GateLang.lean:284`), `Circ.denote` returns the state unchanged (`:926`), and `toEGate`
gives `base .I` (`CircEGateBridge.lean:167`).  So a `Represents` / `FunctionalCorrect` /
`denote_eq_toEGate` statement about `cosetPrepFromZero` on ANY of those rails is a true theorem
about a circuit with no Hadamards — i.e. about the wrong object.

`Circ.toBaseCom` (`GateLangLower.lean:64`) is the only H-faithful route, and plan §3 Arm B records
that it has three defs and zero theorems.  Recorded here as a Prop so the fact is discovered by
reading the API rather than by proving something vacuous. -/

theorem hadamardsBody_not_basisDefined (baseE nE : GExpr) :
    (hadamardsBody baseE nE).basisDefined = false := rfl

/-- **★ `Circ.denote` ERASES the coset prep's superposition step** — the Hadamard sweep is
LITERALLY the identity on the basis-state semantics, at every base, width, environment and state.

⚠ Note the shape of the proof: `Circ.denote _ _ (.H _) acc = acc` definitionally, so the loop's
fold function is `fun acc _ => acc` and the result is independent of the range.  Nothing about the
parameters is used — which is exactly how total the erasure is. -/
theorem hadamardsBody_denote_is_identity (env : VarEnv) (aenv : ArrEnv) (baseE nE : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    Circ.denote env aenv (hadamardsBody baseE nE) s = s := by
  show (List.range _).foldl _ s = _
  have hgen : ∀ (l : List Nat) (t : (Nat → Bool) × (Nat → Bool)),
      l.foldl (fun acc k => Circ.denote (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
        (Circ.H (GExpr.add baseE (.var "i"))) acc) t = t := by
    intro l
    induction l with
    | nil => intro t; rfl
    | cons k ks ih => intro t; exact ih t
  exact hgen _ s

/-! ⚠ The corresponding statement for `Circ.toGate` is NOT here, and its absence is the hierarchy
working.  It has to be phrased at the level of the ACTION — `toGate` of the loop is a chain of
`Gate.seq _ Gate.I`, and `Gate.seq I I` is not syntactically `I` — and `Gate.applyNat` lives in
`FormalRV.Arithmetic.Correctness`, which R11 forbids a SYNTAX module to import.  So it lives in
`Coset/Functional.lean`, one tier up, as `hadamards_toGate_acts_as_identity`. -/

end FormalRV.Shor.ProgramAdapters.GE2021CosetBodies

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamards_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cxCascade_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.majBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.umaBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocMajBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocUmaBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocAdderBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.accYSwapBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.addConstIntoBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.ctrlAddConstBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.mulAccConstBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.mulInPlaceBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cosetPrepBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cxCascadeBody_flags
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.majBody_flags
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.umaBody_flags
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepConstBody_flags
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.prepMaskedBody_flags
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocMajBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocUmaBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocAdderBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.accYSwapBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.addConstIntoBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.ctrlAddConstBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.mulInPlaceBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cosetPrepBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocAdderBody_cost_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.relocAdderBody_wires_nil
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamardsBody_not_basisDefined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.hadamardsBody_denote_is_identity

-- The three anchors that close the ideal-QFT program's last transcription gap, with their controls.
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroMajChainBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroUmaChainRevBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroAdderBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroMajChainBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroUmaChainRevBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroAdderBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroMajChainBody_is_not_plain_forRange
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaroUmaChainRevBody_is_not_plain_forRange
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetBodies.cuccaro_chains_use_different_loop_forms
