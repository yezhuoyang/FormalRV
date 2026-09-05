import FormalRV.Audit.GidneyEkera2021.Semantic.SegCohShared
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.Examples.Lookup.SegCohAssemble
import FormalRV.Examples.Lookup.Rows

/-!
# GE QROM circuit transport and the straight-layout specialization

The actual GE QROM and Lookup QROM elaborate to the same circuit at every depth.
The corrected GE contract uses `segWord` over the full segmented target region, including
zero gap wires, and permits targets before the address workspace. Lookup's existing row
instead uses a strided writer and an ordered layout. Its prepared result is retained below
under those explicit restrictions; it is not a proof of the corrected GE source contract.
The former field-equality transport and its now-inapplicable GE row wrapper were removed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt isGround elab_ge_of_ground)
open FormalRV.Examples.Lookup (lkGadgets lkSegBody lkSegReq lkDefs)

/-- GE2021's `unaryQROMSegCoh` body, READ OFF ITS PARSE.  ⚠ Not a Lean restatement of the gadget:
    the only thing named here is `geGadgets`, which is `prog_env`'s reading of the `.prog` file. -/
def geSegBody : Circ :=
  ((geGadgets.find? (fun g => g.name == "unaryQROMSegCoh")).map (·.body)).getD Circ.skip

/-- the twelve-parameter substitution `elab_call_idM` builds at a call — GE2021's parameter list,
    which differs from `40_Lookup.prog`'s in the ninth name ONLY (`ctrl` for `ctlW`). -/
def geSigma (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) : List (String × GExpr) :=
  [("d", .lit d), ("W", .lit W), ("addrBase", .lit addrB), ("ancBase", .lit ancB),
   ("posBase", .lit posB), ("posStride", .lit posS), ("segLen", .lit segL),
   ("segStride", .lit segS), ("ctrl", .lit ctl), ("base", .lit base), ("tOff", .lit tOff),
   ("cb", .lit cb)]

/-- **THE TERM GE2021's ELABORATOR RECURSES ON** — its body with every parameter a literal. -/
def geSegB (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) : Circ :=
  geSegBody.substE (geSigma d W addrB ancB posB posS segL segS ctl base tOff cb)

/-- ★ `geSegB` IS what a call elaborates to — the pin that stops it being a lookalike. -/
theorem geSegB_is_the_call_body (f : Nat)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 1) env
        (Circ.call "unaryQROMSegCoh"
          [.lit d, .lit W, .lit addrB, .lit ancB, .lit posB, .lit posS, .lit segL, .lit segS,
           .lit ctl, .lit base, .lit tOff, .lit cb] MapExpr.idM)
      = elabAt geGadgets aenv f env
          (geSegB d W addrB ancB posB posS segL segS ctl base tOff cb) := rfl

/-- ★★★★★★★ **ONE LEVEL OF GE2021's RECURSION IS `40_Lookup.prog`'s `segElabStep`, VERBATIM.**

Same shape, same wires, same record slots, same two sub-calls at the same two fuels — and the
`segElabStep` cited is `Corpus/Lookup/SegCohLowering`'s own, not a copy.  At a SYMBOLIC `d`. -/
theorem geSegB_succ_elab (f : Nat)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 13) env
        (geSegB (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb)
      = FormalRV.Examples.Lookup.SegCohLowering.segElabStep d addrB ancB ctl cb
          (elabAt geGadgets aenv (f + 9) env
            (geSegB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
          (elabAt geGadgets aenv (f + 7) env
            (geSegB d W addrB ancB posB posS segL segS (ancB + d) base tOff
              (cb + 2 ^ d - 1))) := rfl

/-- ★★★★★★★ **AND GE2021's `d = 0` BRANCH IS `40_Lookup.prog`'s OWN `segLeaf`.**  The table read,
    the segment arithmetic and the control wire all coincide once the parameters are literals. -/
theorem geSegB_zero_elab (f : Nat)
    (W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 4) env
        (geSegB 0 W addrB ancB posB posS segL segS ctl base tOff cb)
      = elabAt geGadgets aenv (f + 3) env
          (FormalRV.Examples.Lookup.SegCohLowering.segLeaf W posB posS segL segS ctl base tOff) := rfl

/-- ⚠⚠⚠ **AND THE TWO PINS ARE NOT COMPARING IDENTICAL TERMS.**  The SUBSTITUTED bodies really do
    differ — this is `d = 2` at the same twelve arguments `SegCohShared` §1 uses — so the `rfl`s
    above are the elaborator collapsing two distinct ASTs, not two copies of one.

    ★ Without this control the whole section could be a tautology about one term written twice,
    which is exactly the `a-tally-is-not-a-text-and-a-selftest-can-test-a-fiction` failure. -/
theorem geSegB_ne_lkSegB :
    geSegB 2 3 0 4 20 1 2 3 30 5 0 40
      ≠ FormalRV.Examples.Lookup.SegCohLowering.segB 2 3 0 4 20 1 2 3 30 5 0 40 := by decide


/-! ## §5 ★★★★★★★ THE DEPTH INDUCTION — GE2021's ELABORATION **IS** `40_Lookup.prog`'s

§4 gives the two facts a depth induction needs (the step and the leaf).  This runs it.

⚠ **THE TWO ENVIRONMENTS ARE INDEPENDENT, AND THEY HAVE TO BE.**  `geSegBody` reads its parameters
from a `VarEnv` binding `ctrl`; `lkSegBody` reads them from one binding `ctlW`.  Those two `VarEnv`s
are not equal and cannot be made equal, so the induction below quantifies them SEPARATELY.  It costs
nothing — after substitution the only free name left is the leaf's loop variable, which the
`forRange` binds itself — and it is exactly what the composition needs. -/

/-- GE2021's twelve parameters as a `VarEnv`.  ⚠ Ninth entry `ctrl`, against `segEnv`'s `ctlW`. -/
def geSegEnv (extra : VarEnv) (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) :
    VarEnv :=
  ("d", d) :: ("W", W) :: ("addrBase", addrB) :: ("ancBase", ancB) :: ("posBase", posB) ::
  ("posStride", posS) :: ("segLen", segL) :: ("segStride", segS) :: ("ctrl", ctl) ::
  ("base", base) :: ("tOff", tOff) :: ("cb", cb) :: extra

/-- one level of the elaborator on the UN-substituted body, under that `VarEnv`. -/
theorem geSegBody_succ_elab (f : Nat) (extra : VarEnv)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 13)
        (geSegEnv extra (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb) geSegBody
      = FormalRV.Examples.Lookup.SegCohLowering.segElabStep d addrB ancB ctl cb
          (elabAt geGadgets aenv (f + 9)
            (geSegEnv extra (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb)
            (geSegB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
          (elabAt geGadgets aenv (f + 7)
            (geSegEnv extra (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb)
            (geSegB d W addrB ancB posB posS segL segS (ancB + d) base tOff
              (cb + 2 ^ d - 1))) := rfl

theorem geSegBody_zero_elab (f : Nat) (extra : VarEnv)
    (W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 4)
        (geSegEnv extra 0 W addrB ancB posB posS segL segS ctl base tOff cb) geSegBody
      = elabAt geGadgets aenv (f + 3)
          (geSegEnv extra 0 W addrB ancB posB posS segL segS ctl base tOff cb)
          (FormalRV.Examples.Lookup.SegCohLowering.segLeaf W posB posS segL segS ctl base
            tOff) := rfl

/-- ★ the residual: the body and the SUBSTITUTED body elaborate alike at the working fuel. -/
theorem geSegBody_elab_eq_geSegB (extra : VarEnv)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt geGadgets aenv (6 * d + 7)
        (geSegEnv extra d W addrB ancB posB posS segL segS ctl base tOff cb) geSegBody
      = elabAt geGadgets aenv (6 * d + 7)
          (geSegEnv extra d W addrB ancB posB posS segL segS ctl base tOff cb)
          (geSegB d W addrB ancB posB posS segL segS ctl base tOff cb) := by
  cases d with
  | zero =>
      exact (geSegBody_zero_elab 3 extra W addrB ancB posB posS segL segS ctl base tOff cb
          aenv).trans
        (geSegB_zero_elab 3 W addrB ancB posB posS segL segS ctl base tOff cb _ aenv).symm
  | succ d =>
      exact (geSegBody_succ_elab (6 * d) extra d W addrB ancB posB posS segL segS ctl base tOff cb
          aenv).trans
        (geSegB_succ_elab (6 * d) d W addrB ancB posB posS segL segS ctl base tOff cb _ aenv).symm

open FormalRV.Examples.Lookup.SegCohLowering (segB segB_zero_elab segB_succ_elab)
open FormalRV.Examples.Lookup.SegCohAssemble (segLeaf_elab_gen segB_lowering_gen)

/-- ★★★★★★★ **AT EVERY DEPTH, GE2021's SUBSTITUTED BODY ELABORATES TO `40_Lookup.prog`'s.**

The induction §4 made available.  The step is `geSegB_succ_elab` against `segB_succ_elab` — the
SAME `segElabStep` on both sides, so the two recursions differ in nothing but their sub-terms, which
the induction hypothesis identifies.  The leaf is `segLeaf_elab_gen`, now generic in the gadget
environment, whose right-hand side mentions no environment at all.

⚠ The `6*d+9` fuel on the first sub-call is raised to `6*d+7` on BOTH sides by `elab_ge_of_ground`;
GE2021's groundness is not proved separately but READ OFF the induction hypothesis, which is the
only reason this does not need a second `segB_lowering_gen`. -/
theorem geSegB_elab_eq (d : Nat) :
    ∀ (W addrB ancB posB posS segL segS ct base tOff cb : Nat) (envG envL : VarEnv)
      (aenv : ArrEnv),
      elabAt geGadgets aenv (6 * d + 7) envG
          (geSegB d W addrB ancB posB posS segL segS ct base tOff cb)
        = elabAt lkGadgets aenv (6 * d + 7) envL
            (segB d W addrB ancB posB posS segL segS ct base tOff cb) := by
  induction d with
  | zero =>
      intro W addrB ancB posB posS segL segS ct base tOff cb envG envL aenv
      rw [geSegB_zero_elab 3 W addrB ancB posB posS segL segS ct base tOff cb envG aenv,
          segB_zero_elab 3 W addrB ancB posB posS segL segS ct base tOff cb envL aenv,
          segLeaf_elab_gen geGadgets W posB posS segL segS ct base tOff envG aenv 3,
          segLeaf_elab_gen lkGadgets W posB posS segL segS ct base tOff envL aenv 3]
  | succ d ih =>
      intro W addrB ancB posB posS segL segS ct base tOff cb envG envL aenv
      have hgL : isGround (elabAt lkGadgets aenv (6 * d + 7) envL
          (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb)) = true :=
        (segB_lowering_gen d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb
          0 envL aenv).1
      have hgG : isGround (elabAt geGadgets aenv (6 * d + 7) envG
          (geSegB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
          = true := by
        rw [ih W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb envG envL aenv]
        exact hgL
      -- ⚠ the two `key`s are ASCRIBED at `6*(d+1)+7`; `*_succ_elab` proves them at the DEFEQ
      --   spelling `6*d+13`, and `rw` matches syntactically, so the ascription is load-bearing.
      have keyG : elabAt geGadgets aenv (6 * (d + 1) + 7) envG
            (geSegB (d + 1) W addrB ancB posB posS segL segS ct base tOff cb)
          = FormalRV.Examples.Lookup.SegCohLowering.segElabStep d addrB ancB ct cb
              (elabAt geGadgets aenv (6 * d + 9) envG
                (geSegB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
              (elabAt geGadgets aenv (6 * d + 7) envG
                (geSegB d W addrB ancB posB posS segL segS (ancB + d) base tOff
                  (cb + 2 ^ d - 1))) :=
        geSegB_succ_elab (6 * d) d W addrB ancB posB posS segL segS ct base tOff cb envG aenv
      have keyL : elabAt lkGadgets aenv (6 * (d + 1) + 7) envL
            (segB (d + 1) W addrB ancB posB posS segL segS ct base tOff cb)
          = FormalRV.Examples.Lookup.SegCohLowering.segElabStep d addrB ancB ct cb
              (elabAt lkGadgets aenv (6 * d + 9) envL
                (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
              (elabAt lkGadgets aenv (6 * d + 7) envL
                (segB d W addrB ancB posB posS segL segS (ancB + d) base tOff
                  (cb + 2 ^ d - 1))) :=
        segB_succ_elab (6 * d) d W addrB ancB posB posS segL segS ct base tOff cb envL aenv
      rw [keyG, keyL,
          elab_ge_of_ground geGadgets aenv (6 * d + 7) _ envG hgG (6 * d + 9) (by omega),
          elab_ge_of_ground lkGadgets aenv (6 * d + 7) _ envL hgL (6 * d + 9) (by omega),
          ih W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb envG envL aenv,
          ih W addrB ancB posB posS segL segS (ancB + d) base tOff (cb + 2 ^ d - 1)
            envG envL aenv]

/-- ★★★★★★★ **THE CIRCUIT HALF, CLOSED.**  GE2021's gadget body and `40_Lookup.prog`'s elaborate to
    the SAME `Circ`, at a symbolic depth, each under its own artifact's `VarEnv`. -/
theorem geSegBody_elab_eq_lkSegBody (extra extraL : VarEnv)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt geGadgets aenv (6 * d + 7)
        (geSegEnv extra d W addrB ancB posB posS segL segS ctl base tOff cb) geSegBody
      = elabAt lkGadgets aenv (6 * d + 7)
          (FormalRV.Examples.Lookup.SegCohLowering.segEnv extraL d W addrB ancB posB posS
            segL segS ctl base tOff cb)
          FormalRV.Examples.Lookup.lkSegBody := by
  rw [geSegBody_elab_eq_geSegB extra d W addrB ancB posB posS segL segS ctl base tOff cb aenv,
      FormalRV.Examples.Lookup.SegCohLowering.lkSegBody_elab_eq_segB extraL d W addrB ancB
        posB posS segL segS ctl base tOff cb aenv]
  exact geSegB_elab_eq d W addrB ancB posB posS segL segS ctl base tOff cb _ _ aenv


open FormalRV.Examples.Lookup.SegCohAssemble (aenvOf leafTgt)
open FormalRV.Examples.Lookup.SegCohLowering (segEnv)
open FormalRV.Examples.Lookup.ArbCtx (LkCtxAt)

/-- The retained prepared theorem is about Lookup's straight-layout assertion, applied
only when the actual GE target map equals that assertion's strided map. It supplies no
contract for general GE segmented layouts or for arbitrary surrounding states. -/
theorem geSeg_straight_prepared
    (cL : Ctx) (extra extraL : VarEnv)
    (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (hc : LkCtxAt cL d W addrB ancB posB posS ct base tOff tf)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hWf : W + 2 ≤ 64)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt geGadgets (aenvOf tv) (6 * d + 7)
        (geSegEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) geSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extraL d W addrB ancB posB posS sl ss ct base tOff cb) 0
      = some C) :
    specTriple lkSegReq lkDefs 64 cL dim C := by
  apply FormalRV.Examples.Lookup.Rows.unaryQROMSegCoh_correct cL extraL
    d W addrB ancB posB posS sl ss ct base tOff cb dim tv tf hc htf hWf hps haa hap hpc hcc hcd
    htgt C
  rw [← geSegBody_elab_eq_lkSegBody extra extraL d W addrB ancB posB posS sl ss ct base tOff cb
    (aenvOf tv)]
  exact hC

end FormalRV.Audit.GidneyEkera2021.SemanticProof