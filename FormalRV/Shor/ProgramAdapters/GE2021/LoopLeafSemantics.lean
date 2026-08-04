/-
  FormalRV.Shor.ProgramAdapters.GE2021.LoopLeafSemantics
  ══════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **EVERY CX-LOOP LEAF IN THE FROZEN LIBRARY, GIVEN ITS SEMANTICS ON THE
  DENSITY RAIL — one rule, then every gadget that is an instance of it.**

  ## What this closes

  The frozen library's plumbing leaves — `cxCascade`, `copyWindowTo`, `finalCxCascade` — are each a
  `Circ.forRange` whose body is a single `Circ.CX`.  None of them had a semantic theorem on the
  H-faithful rail; they were covered only by cost, layout and wire-set columns.

  §1 proves the rule ONCE, for an arbitrary CX loop at arbitrary strides and bounds:

      (forRange v lo hi (CX aE bE)).toBaseCom  =  some (blockProd cells …)
      that blockProd                            ⩮  embedU (npar (hi − lo) (fun k => CNOT aₖ bₖ))

  §2 then anchors each frozen gadget to the loop shape by `rfl`, and §3 reads off its channel.
  ⇒ Adding the next such gadget is two lines, not a module.

  ## Why `npar` is the right target

  `npar` is the form the repo's UNITARY theory speaks (`Core/UnitaryOps.lean:829`), and that theory
  cannot see a `Circ` at all.  Landing a gadget as `embedU (npar …)` is what makes it answerable to
  `uc_eval`-level reasoning — the same step that took `hadamards` from "provably the identity on every
  rail the repo could reach" to a real superposition-preparing gadget in
  `Coset/HadamardChannel.lean`.

  ## Method note — there is no bespoke work here

  Everything is `FoldAlgebra.toBaseCom_forRange_blockProd` composed with
  `FoldAlgebra.blockProd_embedU_npar`.  The per-cell obligation is `rfl`, because `Circ.CX` lowers
  directly to `Com.embedU (BaseUCom.CNOT …)` (`GateLangLower.lean:68-69`).

  ⚠ **Deliberately NOT claimed:** what these unitaries DO to a basis state.  That is a separate
  statement (`Gate.applyNat`-level) and the honest place for it is the `Gate` rail, where these
  gadgets are already covered.  §1–§3 pin the gadget's channel; they do not restate its arithmetic.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.FoldAlgebra
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (npar)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
  (blockProd toBaseCom_forRange_blockProd toBaseCom_forRangeDown_blockProd blockProd_embedU_npar)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease
  (measStep measStep_c_equiv_measBitUncompute_of_equiv)
open FormalRV.Shor.MeasuredLookupUncompute (measBitUncompute)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE RULE — a CX loop is `npar` of CNOTs -/

/-- The absolute control/target wires a CX loop assigns to iteration `k`. -/
def cxWire (aenv : ArrEnv) (env : VarEnv) (off : Nat) (v : String) (lo eE : GExpr) (k : Nat) :
    Nat :=
  off + eE.eval ((v, lo.eval env aenv + k) :: env) aenv

/-- **★★★★ A CX LOOP'S DENSITY IMAGE IS A `blockProd` OF GENUINE `CNOT` CELLS.**

No hypotheses at all: the per-cell lowering is `rfl`.  Every stride, every bound, every environment. -/
theorem cxLoop_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi aE bE : GExpr) :
    (Circ.forRange v lo hi (Circ.CX aE bE)).toBaseCom aenv dim env off
      = some (blockProd
          (fun k => Com.embedU (BaseUCom.CNOT
            (cxWire aenv env off v lo aE k) (cxWire aenv env off v lo bE k)))
          (List.range (hi.eval env aenv - lo.eval env aenv))) :=
  toBaseCom_forRange_blockProd aenv env off v lo hi _ _ (fun _ => rfl)

/-- **★★★★★ …AND THAT SWEEP IS ONE UNITARY: `npar` OF CNOTs.**

⇒ This is the statement that puts a plumbing leaf in contact with the repo's `uc_eval` theory.  It is
the CX analogue of `Coset/HadamardChannel.hadamardsBody_c_equiv_npar`, and it holds for EVERY CX loop
in the library at once rather than one gadget at a time. -/
theorem cxLoop_c_equiv_npar (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi aE bE : GExpr) :
    ∃ C : BaseCom dim,
      (Circ.forRange v lo hi (Circ.CX aE bE)).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (Com.embedU (npar (hi.eval env aenv - lo.eval env aenv)
          (fun k => BaseUCom.CNOT
            (cxWire aenv env off v lo aE k) (cxWire aenv env off v lo bE k)))) :=
  ⟨_, cxLoop_toBaseCom dim aenv env off v lo hi aE bE, blockProd_embedU_npar hd _ _⟩

/-! ## §2. ⚠★★★ THE FROZEN GADGETS THAT ARE INSTANCES — each pinned by `rfl`

Every anchor below reads the body out of `gidneyGadgets` and shows it IS a CX loop.  Editing any of
these gadgets breaks its line by `rfl` failure, which is what makes §3 a claim about the shipped
program rather than about a term that resembles it. -/

/-- `cxCascade`'s body — the strided CX cascade, the coset arm's only plumbing leaf. -/
def cxCascadeL : Circ :=
  Circ.forRange "i" (.lit 0) (.var "n")
    (Circ.CX (.add (.var "cBase") (.mul (.var "cStride") (.var "i")))
             (.add (.var "tBase") (.mul (.var "tStride") (.var "i"))))

/-- `copyWindowTo`'s body — copies exponent window `j` into the lookup address register.  This is the
gadget the windowed-arithmetic address path depends on. -/
def copyWindowToL : Circ :=
  Circ.forRange "i" (.lit 0) (.var "w")
    (Circ.CX (.add (.add (.var "yBase") (.mul (.var "j") (.var "w"))) (.var "i"))
             (.add (.var "addrBase") (.var "i")))

/-- `finalCxCascade`'s body — the Gidney adder's final CX layer, the one that makes the target hold
`a ⊕ b` before the carry release fires. -/
def finalCxCascadeL : Circ :=
  Circ.forRange "i" (.lit 0) (.var "n")
    (Circ.CX (.mul (.lit 3) (.var "i")) (.add (.mul (.lit 3) (.var "i")) (.lit 1)))

/-- ⚠★★★ All three ARE the frozen library's bodies. -/
theorem the_three_are_library :
    ((gidneyGadgets.find "cxCascade").map (·.body)) = some cxCascadeL
    ∧ ((gidneyGadgets.find "copyWindowTo").map (·.body)) = some copyWindowToL
    ∧ ((gidneyGadgets.find "finalCxCascade").map (·.body)) = some finalCxCascadeL :=
  ⟨rfl, rfl, rfl⟩

/-! ## §3. ★★★★★ THE CHANNELS, READ OFF

Each is §1 at the gadget's own body.  These are the semantic theorems the three gadgets did not have. -/

/-- **★★★★★ `cxCascade`'s CHANNEL** — one `npar` of CNOTs, at every layout. -/
theorem cxCascade_channel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ C : BaseCom dim, cxCascadeL.toBaseCom aenv dim env off = some C
      ∧ c_equiv C (Com.embedU (npar ((GExpr.var "n").eval env aenv - (GExpr.lit 0).eval env aenv)
          (fun k => BaseUCom.CNOT
            (cxWire aenv env off "i" (.lit 0)
              (.add (.var "cBase") (.mul (.var "cStride") (.var "i"))) k)
            (cxWire aenv env off "i" (.lit 0)
              (.add (.var "tBase") (.mul (.var "tStride") (.var "i"))) k)))) :=
  cxLoop_c_equiv_npar dim hd aenv env off "i" (.lit 0) (.var "n") _ _

/-- **★★★★★ `copyWindowTo`'s CHANNEL.** -/
theorem copyWindowTo_channel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ C : BaseCom dim, copyWindowToL.toBaseCom aenv dim env off = some C
      ∧ c_equiv C (Com.embedU (npar ((GExpr.var "w").eval env aenv - (GExpr.lit 0).eval env aenv)
          (fun k => BaseUCom.CNOT
            (cxWire aenv env off "i" (.lit 0)
              (.add (.add (.var "yBase") (.mul (.var "j") (.var "w"))) (.var "i")) k)
            (cxWire aenv env off "i" (.lit 0) (.add (.var "addrBase") (.var "i")) k)))) :=
  cxLoop_c_equiv_npar dim hd aenv env off "i" (.lit 0) (.var "w") _ _

/-- **★★★★★ `finalCxCascade`'s CHANNEL.** -/
theorem finalCxCascade_channel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) :
    ∃ C : BaseCom dim, finalCxCascadeL.toBaseCom aenv dim env off = some C
      ∧ c_equiv C (Com.embedU (npar ((GExpr.var "n").eval env aenv - (GExpr.lit 0).eval env aenv)
          (fun k => BaseUCom.CNOT
            (cxWire aenv env off "i" (.lit 0) (.mul (.lit 3) (.var "i")) k)
            (cxWire aenv env off "i" (.lit 0)
              (.add (.mul (.lit 3) (.var "i")) (.lit 1)) k)))) :=
  cxLoop_c_equiv_npar dim hd aenv env off "i" (.lit 0) (.var "n") _ _

/-! ## §5. ★★★★★ THE MEASURED LEAF — `powerProductRelease`

The library's paper-faithful measured uncompute (GE2021 main.tex:595, citing Berry et al. appendix C):
a descending sweep over layers `i`, and inside each an ascending sweep over masks `S`, X-basis
measuring every `|S| ≥ 2` power product and correcting it with a CZ.

§5a is the anchor that matters: **every cell of that double sweep IS `MeasuredRelease.measStep`** —
`rfl` against the frozen library, so it is the shipped gadget and not a re-transcription.  §5b then
gives each cell its channel: Gidney's `measBitUncompute`.

⚠ The correction is written `Circ.CZ`, which lowers to a five-gate `controlled_Rz` at `λ = -π` rather
than to `BaseUCom.CZ` syntactically.  §5b therefore takes the correction's lowering as a HYPOTHESIS
(`hb`/`hBP`) instead of naming it.  Identifying `Circ.CZ` with `BaseUCom.CZ` is a separate `uc_eval`
computation and is NOT done here. -/

/-- The measured cell at layer `i`, mask `S`: the wire being released. -/
def ppReleaseWire : GExpr :=
  .add (.add (.var "ppBase") (.var "S")) (.pow (.lit 2) (.var "i"))

/-- Its CZ correction: the phase fixup pairing the surviving product with the address bit. -/
def ppReleaseFixup : Circ :=
  Circ.CZ (.add (.var "ppBase") (.var "S")) (.add (.var "addrBase") (.var "i"))

/-- **⚠★★★★★ §5a — EVERY CELL OF THE SHIPPED RELEASE IS `measStep`.**

`rfl` against `gidneyGadgets`.  ⇒ The frozen `powerProductRelease` is exactly a descending sweep of
ascending sweeps of Gidney measured-uncompute steps, followed by the Clifford copy-back and the
`|1⟩`-slot reset.  Editing the gadget breaks this line. -/
theorem ppRelease_is_a_measStep_sweep :
    ((gidneyGadgets.find "powerProductRelease").map (·.body))
      = some (Circ.seq
          (Circ.forRangeDown "i" (.var "k")
            (Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
              (measStep ppReleaseWire ppReleaseFixup)))
          (Circ.seq
            (Circ.forRange "i" (.lit 0) (.var "k")
              (Circ.CX (.add (.var "addrBase") (.var "i"))
                       (.add (.var "ppBase") (.pow (.lit 2) (.var "i")))))
            (Circ.X (.var "ppBase")))) := rfl

/-- **★★★★★ §5b — AND EACH CELL'S CHANNEL IS GIDNEY'S MEASURED UNCOMPUTE.**

Given only that the CZ correction lowers to some unitary `P`, the shipped cell is
`measBitUncompute dim q P` — the interleaved measured-uncompute the coherence theory
(`MeasuredLookupUncompute`, `MeasuredANDUncompute.measANDUncompute_perfect`) is stated about.

⇒ Composed with §5a this says: the paper-faithful release is, cell by cell, the channel the theory
already knows how to reason about. -/
theorem ppRelease_cell_channel (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (P : BaseUCom dim) (B : BaseCom dim)
    (hb : ppReleaseFixup.toBaseCom aenv dim env off = some B)
    (hBP : c_equiv B (Com.embedU P)) :
    ∃ C : BaseCom dim,
      (measStep ppReleaseWire ppReleaseFixup).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (measBitUncompute dim (off + ppReleaseWire.eval env aenv) P) :=
  measStep_c_equiv_measBitUncompute_of_equiv aenv dim env off _ _ P B hb hBP

/-- ⚠★★ **The cell is not `skip`**: it really contains a Hadamard, a measurement and a conditional. -/
theorem ppRelease_cell_is_not_trivial :
    measStep ppReleaseWire ppReleaseFixup
      ≠ Circ.skip := by
  intro h
  exact Circ.noConfusion h

/-! ## §4. ⚠ NON-DEGENERACY

A channel theorem about a loop that emits nothing would hold vacuously. -/

/-- ⚠★★ **The cells are real**: at `n = 3`, base 0, stride 1 the cascade emits three distinct CNOTs. -/
theorem cxLoop_really_emits (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (Circ.forRange "i" (.lit 0) (.lit 3)
      (Circ.CX (.var "i") (.add (.lit 10) (.var "i")))).toBaseCom aenv dim env 0
      = some (Com.useq (Com.useq (Com.useq Com.cskip
          (Com.embedU (BaseUCom.CNOT (0 + (0 + 0)) (0 + (10 + (0 + 0))))))
          (Com.embedU (BaseUCom.CNOT (0 + (0 + 1)) (0 + (10 + (0 + 1))))))
          (Com.embedU (BaseUCom.CNOT (0 + (0 + 2)) (0 + (10 + (0 + 2)))))) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.cxLoop_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.cxLoop_c_equiv_npar
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.the_three_are_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.cxCascade_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.copyWindowTo_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.finalCxCascade_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.cxLoop_really_emits
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppRelease_is_a_measStep_sweep
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppRelease_cell_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppRelease_cell_is_not_trivial

end

end FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics
