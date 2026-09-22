/-
  FormalRV.Audit.GidneyEkera2021.Semantic.PowerProductRelease — `powerProductRelease`'s row,
  and its resource column, both against the artifact's OWN parsed `spec` block.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.PowerProduct
import FormalRV.Audit.GidneyEkera2021.Resource.Chain
import FormalRV.Audit.Gidney2025.Semantic.LookupPPValue
import FormalRV.Audit.Gidney2025.Semantic.PPReleaseLowering
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpec.Basis.CZBasis
import FormalRV.Verifier.ProofGate

/-! # `powerProductRelease` — THE MEASURING ROW OF `60_GE2021.prog`

THE BLOCK, as the artifact states it (`60_GE2021.prog:908`), over the gadget declared at
`60_GE2021.prog:808` with the record band `c: cb + 2^k - k - 1`:

    spec powerProductRelease:
      ∀ a < 2^k .
        requires  addrBase + k ≤ ppBase  ∧  ppBase + 2^k ≤ dim
                  ∧  ppBase + 2^k ≤ cb
        assumes   {{ |a⟩_q[addrBase, addrBase + k)
                     ⊗ |(Σ S < 2^k . ppSpec(k, a, S)*2^S)⟩_q[ppBase, ppBase + 2^k) }}
        ensures   {{ |a⟩_q[addrBase, addrBase + k)
                     ⊗ |0⟩_q[ppBase, ppBase + 2^k) }}
        outcomes  none
        resource  { toffoli: 0, t: 0, clifford: cliffPPRelease(k),
                    rot: 0, meas: measPPRelease(k) }

★ It is the UNCOMPUTATION of `powerProduct` (§6): the whole `2^k`-wide power-product tree is
measured away and the address band comes back untouched, at the cost of `2^k - k - 1` UNIFORM
record bits.  It is the only MEASURING row in this paper's `powerProduct` spine, so the `assumes`
is not a state the caller prepares out of `|0⟩` — it is the tree `powerProduct` left behind.

HOW IT IS PROVED, in the order the sections come:

* §R0  the two papers transcribe the SAME `Circ`: `pprBody` (GE2021's parse, pinned in
       `Resource/Chain.lean`) is *definitionally* `ppRelBody` (Gidney-25's).  So Gidney-25's
       lowering work is usable here without re-doing it — `two-papers-share-gadgets`.
* §R1  the LOWERING, at an ARBITRARY gadget environment.  `Gidney2025.Semantic.PPReleaseLowering`
       proves this at `gGadgets`; the body is a LEAF (no `Circ.call`), so the environment is
       inert, but the shipped statements PIN it — hence the five theorems are re-run here with
       `genv` abstract and instantiated at `geGadgets`.
* §R2  the power-product WORD.  ⚠ The `.prog` `define`s the BIT (`ppSpec(k, a, S)`), and a band
       writer needs the WORD; the block spells it inline as `Σ S < 2^k . ppSpec(k,a,S)*2^S`.
       `ppWordN` is that fold as a `Nat`, `testBit_ppWordN` says what its bits are.
* §R3  the PARSE, pinned — `binders`/`assumes`/`ensures`/`qWidth`/`unit` by `rfl` against
       `gePPRelReq`, plus `ppr_word_value`: the `assumes` expression EVALUATES to `ppWordN`.
* §R4  THE ROW.  `specTriple_of_basis_mixture` feeds the block's basis writer to
       `MxLC_ppRelease`'s ledger; the `ensures` support is discharged band by band from
       `relAct_clears_pp_at_every_k` (the pp band goes to `false`) and `FixesOn_relAct` (the
       address band rides).
* §R5  the row over the ARTIFACT'S OWN BODY (`ppr_row_from_the_parse`), plus the two anti-vacuity
       halves: a witness point at `k = 2` and the block's own parsed `requires` HOLDING there.
       ⚠ The row needs ONE condition the `requires` text does not state — that the gadget's
       declared record band `c: cb + 2^k - k - 1` ends inside `dim` — so that hypothesis is
       named, pinned as absent (`ppr_requires_is_the_parse`) and discharged at the witness
       (`ppr_record_band_fits_at_the_witness`) rather than quietly carried.
* §R6  the RESOURCE column, from the SAME block: `powerProductRelease_elab_cost` already prices
       the artifact's `Circ.call`; `ppr_specCostOK` supplies the missing half — that the block's
       `resource` LINE denotes those numbers — with a negative control beside it.

⚠ THE `requires` CARRIES NO `0 < k`, DELIBERATELY.  The circuit is correct at `k = 0` (both loops
are empty and the trailing `X` clears the single wire holding the empty product), and the caller
`ge2021Unlookup` cannot discharge `0 < halfLo(w)` at `w = 1`.  That is why §R4 needs
`relAct_clears_pp_at_every_k` rather than Gidney-25's `relAct_clears_pp`, which assumes `0 < a`.

No `sorry`, no `axiom`, no `native_decide`, no hand-built `SpecBlock`: `gePPRelReq` below is the
elaborator reading `FormalRV/Audit/GidneyEkera2021/60_GE2021.prog` off disk.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

open FormalRV.QParamSpec
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.Framework
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (pprBody)
open FormalRV.Audit.Gidney2025.PPRelease
  (ppRelBody relCellCirc relInnerCirc relOuterCirc relUndoCirc
   ancE slotE czCtlE czTgtE
   relInnerCell relInnerBlk relMeasPhase relUndo ppReleaseCom
   wsum relW lamCZ slot_spelling toBaseCom_unrollAsc_lt
   MxLC_ppRelease relBandWidth actFold relInnerAct relUndoAll relUndoAct)
open FormalRV.Examples.Lookup.SegCohLowering
  (toBaseCom_seq_some toBaseCom_CX toBaseCom_H toBaseCom_X toBaseCom_measure toBaseCom_cif)
open FormalRV.QParamSpec.BasisCZ (toBaseCom_cz)
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc)

/-! ## §R0 THE BLOCK, BOUND — the artifact, never a draft and never a hand-built `SpecBlock` -/

qparmspec_def gePPRelReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "powerProductRelease"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**, so a block with only an
`assumes` is an obligation nobody can discharge.  This says the block above is a real target. -/
theorem gePPRelReq_is_a_full_triple :
    (gePPRelReq.assumes.isSome && gePPRelReq.ensures.isSome) = true := rfl

/-- ★ THE TWO PAPERS' TRANSCRIPTIONS ARE THE SAME `Circ`.  `pprBody` is GE2021's pinned parse
(`Resource/Chain.lean`), `ppRelBody` is Gidney-25's; they are DEFINITIONALLY equal, which is what
lets §R1 reuse `Gidney2025.Semantic.PPReleaseLowering` instead of re-deriving it. -/
theorem pprBody_eq_ppRelBody (K A P CB : GExpr) : pprBody K A P CB = ppRelBody K A P CB := rfl

/-! ## §R1 THE LOWERING, AT AN ARBITRARY GADGET ENVIRONMENT

`FormalRV.Audit.Gidney2025.Semantic.PPReleaseLowering` proves exactly this at `gGadgets`.  The body
is a LEAF (no `Circ.call`), so the gadget environment is inert -- but the shipped statements pin it,
so the five theorems are re-run here with it abstract.  The proofs are the shipped ones verbatim. -/

theorem ppr_cell_lower (genv : GadgetEnv) (dim k addrBase ppBase cb i s gf : Nat)
    (kE abE pbE cbE : GExpr) (aenv : ArrEnv) (eenv venv : VarEnv) (hik : i < k)
    (hk : ∀ x : Nat, kE.eval (("S", x) :: eenv) aenv = k)
    (hab : ∀ x : Nat, abE.eval (("S", x) :: eenv) aenv = addrBase)
    (hpb : ∀ x : Nat, pbE.eval (("S", x) :: eenv) aenv = ppBase)
    (hcbv : ∀ x : Nat, cbE.eval (("S", x) :: eenv) aenv = cb)
    (hi : ∀ x : Nat, (GExpr.var "i").eval (("S", x) :: eenv) aenv = i) :
    (elabAt genv aenv (gf + 6) (("S", 1 + s) :: eenv) (relCellCirc kE abE pbE cbE)).toBaseCom
        aenv dim venv 0
      = some (relInnerCell dim k addrBase ppBase i (cb + wsum (relW k) i) s lamCZ) := by
  have hS : (GExpr.var "S").eval (("S", 1 + s) :: eenv) aenv = 1 + s := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  have hanc : (ancE kE pbE).eval (("S", 1 + s) :: eenv) aenv
      = ppBase + (1 + s) + 2 ^ (k - 1 - i) := by
    show pbE.eval _ aenv + (GExpr.var "S").eval _ aenv
        + 2 ^ (kE.eval _ aenv - 1 - (GExpr.var "i").eval _ aenv) = _
    rw [hpb (1 + s), hS, hk (1 + s), hi (1 + s)]
  have hslot : (slotE kE cbE).eval (("S", 1 + s) :: eenv) aenv = cb + wsum (relW k) i + s := by
    show cbE.eval _ aenv
        + (2 ^ (GExpr.var "i").eval _ aenv - 1) * 2 ^ (kE.eval _ aenv
            - (GExpr.var "i").eval _ aenv)
        - (GExpr.var "i").eval _ aenv + ((GExpr.var "S").eval _ aenv - 1) = _
    rw [hcbv (1 + s), hk (1 + s), hi (1 + s), hS]
    exact slot_spelling k cb i s hik
  have hctl : (czCtlE pbE).eval (("S", 1 + s) :: eenv) aenv = ppBase + (1 + s) := by
    show pbE.eval _ aenv + (GExpr.var "S").eval _ aenv = _
    rw [hpb (1 + s), hS]
  have htgt : (czTgtE kE abE).eval (("S", 1 + s) :: eenv) aenv = addrBase + (k - 1 - i) := by
    show abE.eval _ aenv + kE.eval _ aenv - 1 - (GExpr.var "i").eval _ aenv = _
    rw [hab (1 + s), hk (1 + s), hi (1 + s)]
    omega
  rw [relCellCirc, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz, FormalRV.QParam.elab_X,
    hanc, hslot, hctl, htgt]
  show (Circ.seq (Circ.H (GExpr.lit _))
      (Circ.seq (Circ.measure (GExpr.lit _) (GExpr.lit _))
        (Circ.cif (GExpr.lit _)
          (Circ.seq (Circ.ctrl (GExpr.lit _) (Circ.Rz (GExpr.lit _) (GExpr.lit 0)))
            (Circ.X (GExpr.lit _)))))).toBaseCom aenv dim venv 0 = _
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_H aenv dim venv _)
    (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_measure aenv dim venv _ _)
      (toBaseCom_cif aenv dim venv _ _ _
        (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_cz dim _ _ aenv venv)
          (toBaseCom_X aenv dim venv _))))

theorem ppr_inner_lower (genv : GadgetEnv) (dim k addrBase ppBase cb i gf : Nat)
    (kE abE pbE cbE : GExpr) (aenv : ArrEnv) (eenv venv : VarEnv) (hik : i < k)
    (hk0 : kE.eval eenv aenv = k)
    (hi0 : (GExpr.var "i").eval eenv aenv = i)
    (hk : ∀ x : Nat, kE.eval (("S", x) :: eenv) aenv = k)
    (hab : ∀ x : Nat, abE.eval (("S", x) :: eenv) aenv = addrBase)
    (hpb : ∀ x : Nat, pbE.eval (("S", x) :: eenv) aenv = ppBase)
    (hcbv : ∀ x : Nat, cbE.eval (("S", x) :: eenv) aenv = cb)
    (hi : ∀ x : Nat, (GExpr.var "i").eval (("S", x) :: eenv) aenv = i) :
    (elabAt genv aenv (gf + 7) eenv (relInnerCirc kE abE pbE cbE)).toBaseCom aenv dim venv 0
      = some (relInnerBlk dim k addrBase ppBase i (cb + wsum (relW k) i) lamCZ) := by
  rw [relInnerCirc, FormalRV.QParam.elab_forRange]
  have hcnt : ((GExpr.lit 2).pow ((kE.sub (GExpr.lit 1)).sub (GExpr.var "i"))).eval
        eenv aenv - (GExpr.lit 1).eval eenv aenv = 2 ^ (k - 1 - i) - 1 := by
    show 2 ^ (kE.eval eenv aenv - 1 - (GExpr.var "i").eval eenv aenv) - 1 = _
    rw [hk0, hi0]
  have hlo : (GExpr.lit 1).eval eenv aenv = 1 := rfl
  rw [hcnt, hlo]
  exact toBaseCom_unrollAsc aenv dim venv 0 _
    (fun s => relInnerCell dim k addrBase ppBase i (cb + wsum (relW k) i) s lamCZ)
    (fun s => ppr_cell_lower genv dim k addrBase ppBase cb i s gf kE abE pbE cbE aenv eenv venv hik
      hk hab hpb hcbv hi)
    (2 ^ (k - 1 - i) - 1)

theorem ppr_outer_lower (genv : GadgetEnv) (dim k addrBase ppBase cb gf : Nat)
    (kE abE pbE cbE : GExpr) (aenv : ArrEnv) (env venv : VarEnv)
    (hk0 : kE.eval env aenv = k)
    (hki : ∀ x : Nat, kE.eval (("i", x) :: env) aenv = k)
    (hk : ∀ x y : Nat, kE.eval (("S", y) :: ("i", x) :: env) aenv = k)
    (hab : ∀ x y : Nat, abE.eval (("S", y) :: ("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x y : Nat, pbE.eval (("S", y) :: ("i", x) :: env) aenv = ppBase)
    (hcbv : ∀ x y : Nat, cbE.eval (("S", y) :: ("i", x) :: env) aenv = cb) :
    (elabAt genv aenv (gf + 8) env (relOuterCirc kE abE pbE cbE)).toBaseCom aenv dim venv 0
      = some (relMeasPhase dim k addrBase ppBase cb lamCZ) := by
  rw [relOuterCirc, FormalRV.QParam.elab_forRange]
  have hcnt : kE.eval env aenv - (GExpr.lit 0).eval env aenv = k := by
    show kE.eval env aenv - 0 = _
    rw [hk0]
    omega
  have hlo : (GExpr.lit 0).eval env aenv = 0 := rfl
  rw [hcnt, hlo]
  show _ = some ((List.range k).foldl
    (fun acc i => Com.useq acc (relInnerBlk dim k addrBase ppBase i (cb + wsum (relW k) i) lamCZ))
      Com.cskip)
  refine toBaseCom_unrollAsc_lt aenv dim venv 0 _ _ k (fun i hik => ?_)
  simp only [Nat.zero_add]
  have hiv : (GExpr.var "i").eval (("i", i) :: env) aenv = i := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  exact ppr_inner_lower genv dim k addrBase ppBase cb i gf kE abE pbE cbE aenv (("i", i) :: env)
    venv hik (hki i) hiv (fun x => hk i x) (fun x => hab i x) (fun x => hpb i x)
    (fun x => hcbv i x) (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])

theorem ppr_undo_lower (genv : GadgetEnv) (dim k addrBase ppBase gf : Nat)
    (kE abE pbE : GExpr) (aenv : ArrEnv) (env venv : VarEnv)
    (hk0 : kE.eval env aenv = k)
    (hpb0 : pbE.eval env aenv = ppBase)
    (hab : ∀ x : Nat, abE.eval (("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x : Nat, pbE.eval (("i", x) :: env) aenv = ppBase) :
    (elabAt genv aenv (gf + 8) env (relUndoCirc kE abE pbE)).toBaseCom aenv dim venv 0
      = some (relUndo dim k addrBase ppBase) := by
  rw [relUndoCirc, FormalRV.QParam.elab_seq]
  show _ = some (Com.useq _ _)
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_forRange]
    have hcnt : kE.eval env aenv - (GExpr.lit 0).eval env aenv = k := by
      show kE.eval env aenv - 0 = _
      rw [hk0]; omega
    have hlo : (GExpr.lit 0).eval env aenv = 0 := rfl
    rw [hcnt, hlo]
    refine toBaseCom_unrollAsc aenv dim venv 0 _
      (fun i => Com.embedU (BaseUCom.CNOT (addrBase + i) (ppBase + 2 ^ i))) (fun i => ?_) k
    rw [FormalRV.QParam.elab_CX]
    have h1 : (abE.add (GExpr.var "i")).eval (("i", 0 + i) :: env) aenv = addrBase + i := by
      show abE.eval _ aenv + (GExpr.var "i").eval _ aenv = _
      rw [hab (0 + i)]
      have hh : (GExpr.var "i").eval (("i", 0 + i) :: env) aenv = i := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      rw [hh]
    have h2 : (pbE.add ((GExpr.lit 2).pow (GExpr.var "i"))).eval (("i", 0 + i) :: env) aenv
        = ppBase + 2 ^ i := by
      show pbE.eval _ aenv + 2 ^ (GExpr.var "i").eval _ aenv = _
      rw [hpb (0 + i)]
      have hh : (GExpr.var "i").eval (("i", 0 + i) :: env) aenv = i := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      rw [hh]
    rw [h1, h2]
    exact toBaseCom_CX aenv dim venv _ _
  · rw [FormalRV.QParam.elab_X, hpb0]
    exact toBaseCom_X aenv dim venv _

theorem ppr_body_lower (genv : GadgetEnv) (dim k addrBase ppBase cb gf : Nat)
    (kE abE pbE cbE : GExpr) (aenv : ArrEnv) (env venv : VarEnv)
    (hk0 : kE.eval env aenv = k)
    (hpb0 : pbE.eval env aenv = ppBase)
    (habi : ∀ x : Nat, abE.eval (("i", x) :: env) aenv = addrBase)
    (hpbi : ∀ x : Nat, pbE.eval (("i", x) :: env) aenv = ppBase)
    (hki : ∀ x : Nat, kE.eval (("i", x) :: env) aenv = k)
    (hk : ∀ x y : Nat, kE.eval (("S", y) :: ("i", x) :: env) aenv = k)
    (hab : ∀ x y : Nat, abE.eval (("S", y) :: ("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x y : Nat, pbE.eval (("S", y) :: ("i", x) :: env) aenv = ppBase)
    (hcbv : ∀ x y : Nat, cbE.eval (("S", y) :: ("i", x) :: env) aenv = cb) :
    (elabAt genv aenv (gf + 9) env (pprBody kE abE pbE cbE)).toBaseCom aenv dim venv 0
      = some (ppReleaseCom dim k addrBase ppBase cb lamCZ) := by
  rw [pprBody_eq_ppRelBody, ppRelBody, FormalRV.QParam.elab_seq]
  show _ = some (Com.useq _ _)
  exact toBaseCom_seq_some aenv dim venv 0 _ _ _ _
    (ppr_outer_lower genv dim k addrBase ppBase cb gf kE abE pbE cbE aenv env venv
      hk0 hki hk hab hpb hcbv)
    (ppr_undo_lower genv dim k addrBase ppBase gf kE abE pbE aenv env venv hk0 hpb0 habi hpbi)

/-! ## §R2 THE POWER-PRODUCT WORD — the value the `assumes` band carries

The `.prog` names the BIT (`ppSpec(k, a, S)`, `60_GE2021.prog:55`).  A band writer needs the WORD,
and the block spells it inline as `Σ S < 2^k . ppSpec(k, a, S)*2^S`.  This section says what that
expression evaluates to and what its bits are. -/

/-- a bit-vector folded LSB-first into a natural, in exactly the shape `valN_sum` produces. -/
def bitsFold (cf : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc S => acc + cf S * 2 ^ S) 0

theorem bitsFold_succ (cf : Nat → Nat) (n : Nat) :
    bitsFold cf (n + 1) = bitsFold cf n + cf n * 2 ^ n := by
  simp only [bitsFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem bitsFold_lt (cf : Nat → Nat) (hc : ∀ S, cf S ≤ 1) : ∀ n, bitsFold cf n < 2 ^ n := by
  intro n
  induction n with
  | zero => simp [bitsFold]
  | succ m ih =>
      rw [bitsFold_succ]
      have h1 := hc m
      have h2 : cf m * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ h1
      have h3 : (1 : Nat) * 2 ^ m = 2 ^ m := Nat.one_mul _
      have h4 : (2 : Nat) ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

theorem testBit_bitsFold (cf : Nat → Nat) (hc : ∀ S, cf S ≤ 1) :
    ∀ (n w : Nat), w < n → Nat.testBit (bitsFold cf n) w = decide (cf w = 1) := by
  intro n
  induction n with
  | zero => intro w hw; omega
  | succ m ih =>
      intro w hw
      rw [bitsFold_succ]
      rcases Nat.lt_or_ge w m with hlt | hge
      · rcases Nat.eq_zero_or_pos (cf m) with h0 | hpos
        · rw [h0, Nat.zero_mul, Nat.add_zero]
          exact ih w hlt
        · have h1 : cf m = 1 := by have := hc m; omega
          rw [h1, Nat.one_mul, Nat.add_comm, Nat.testBit_two_pow_add_gt hlt]
          exact ih w hlt
      · have hwm : w = m := by omega
        rw [hwm]
        have hlow : bitsFold cf m < 2 ^ m := bitsFold_lt cf hc m
        rcases Nat.eq_zero_or_pos (cf m) with h0 | hpos
        · rw [h0, Nat.zero_mul, Nat.add_zero, Nat.testBit_lt_two_pow hlow]
          simp
        · have h1 : cf m = 1 := by have := hc m; omega
          rw [h1, Nat.one_mul, Nat.add_comm, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow hlow]
          simp

/-- the power-product WORD of address `a` at width `k`: bit `S` is `ppSpec(k, a, S)`. -/
def ppWordN (a k : Nat) : Nat := bitsFold (fun S => ppProd a S k) (2 ^ k)

theorem testBit_ppWordN (a k w : Nat) (hw : w < 2 ^ k) :
    Nat.testBit (ppWordN a k) w = ppUpto a w k := by
  have hc : ∀ S, ppProd a S k ≤ 1 := by
    intro S; rw [ppProd_eq]; cases ppUpto a S k <;> simp
  rw [ppWordN, testBit_bitsFold _ hc (2 ^ k) w hw, ppProd_eq]
  cases ppUpto a w k <;> simp

/-! ## §R3 THE PARSE, PINNED -/

def pprAddrW : Writer :=
  Writer.ketE (SExpr.var "a")
    (Band.range Space.q (SExpr.var "addrBase") ((SExpr.var "addrBase").add (SExpr.var "k")))

def pprAddrBand : Band :=
  Band.range Space.q (SExpr.var "addrBase") ((SExpr.var "addrBase").add (SExpr.var "k"))

def pprPPBand : Band :=
  Band.range Space.q (SExpr.var "ppBase")
    ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "k")))

/-- the `assumes` band value, EXACTLY as the block spells it. -/
def pprWordE : SExpr :=
  SExpr.sum "S" ((SExpr.lit 2).pow (SExpr.var "k"))
    ((SExpr.app "ppSpec" [SExpr.var "k", SExpr.var "a", SExpr.var "S"]).mul
      ((SExpr.lit 2).pow (SExpr.var "S")))

def pprPre : Writer := pprAddrW.tensor (Writer.ketE pprWordE pprPPBand)
def pprPost : Writer := pprAddrW.tensor (Writer.ketConst false pprPPBand)

/-- THE TRANSCRIPTION IS THE ARTIFACT.  ⚠ Not decoration: §R4's driver takes these as `rfl`, so a
`.prog` edit that moved a band or changed `|0⟩` to `|+⟩` breaks HERE first, rather than silently
retargeting the proof at a different obligation. -/
theorem ppr_binders : gePPRelReq.binders
    = [("a", some ((SExpr.lit 2).pow (SExpr.var "k")))] := rfl
theorem ppr_assumes : gePPRelReq.assumes = some { ket := Ket.w pprPre } := rfl
theorem ppr_ensures : gePPRelReq.ensures = some { ket := Ket.w pprPost } := rfl
theorem ppr_qWidth : gePPRelReq.qWidth
    = some ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "k"))) := rfl
theorem ppr_unit : gePPRelReq.unit = "powerProductRelease" := rfl

/-- ★★ THE `requires` IS THREE CONJUNCTS — pinned, because what it does NOT say is load-bearing.
There is no `0 < k`, and (see `ppr_record_band_fits_at_the_witness`) no bound saying the DECLARED
record band `c: cb + 2^k - k - 1` ends inside `dim`, even though `ppr_correct` needs one. -/
theorem ppr_requires_is_the_parse : gePPRelReq.requires =
    SProp'.and
      (SProp'.cmp CmpOp.le ((SExpr.var "addrBase").add (SExpr.var "k")) (SExpr.var "ppBase"))
      (SProp'.and
        (SProp'.cmp CmpOp.le
          ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "k"))) (SExpr.var "dim"))
        (SProp'.cmp CmpOp.le
          ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "k"))) (SExpr.var "cb"))) := rfl

open FormalRV.QParamSpec.BasisRail (pureOf)
open FormalRV.QParamSpec.BasisRail (valN_var valN_lit valN_add valN_mul valN_pow valN_sub valN_toN
  valN_sum writer_proj_support writerCells strideWires wires_range_q
  writeBits_stride_at writeBits_stride_off)
open FormalRV.Audit.Gidney2025.LookupPP (relAct FixesOn_relAct relAct_clears_pp update_read_eq
  writerCells_rangeAt_mem writerCells_rangeConst_mem notMem_strideWires mem_strideWires)
open FormalRV.Examples.MeasAdder (specTriple_of_basis_mixture bandMix_support bandMix_conjT)
open FormalRV.Examples.MeasAdder.Spec (bandMix)

/-- the `assumes` expression, evaluated. -/
theorem ppr_word_value (F : Nat) (cx : Ctx) (k a : Nat)
    (hkl : cx.lookupVar "k" = ((k : Nat) : ℂ))
    (hal : cx.lookupVar "a" = ((a : Nat) : ℂ)) :
    SExpr.evalF geDefs (F + 2) cx pprWordE = ((ppWordN a k : Nat) : ℂ) := by
  have hkv : SExpr.evalF geDefs (F + 2) cx ((SExpr.lit 2).pow (SExpr.var "k"))
      = ((2 ^ k : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hkl)
  rw [pprWordE]
  refine (valN_sum geDefs (F + 2) cx "S" _ _ (2 ^ k)
    (fun S => ppProd a S k * 2 ^ S) hkv ?_).trans rfl
  intro S _
  refine valN_mul geDefs (F + 2) _ _ _ (ppProd a S k) (2 ^ S) ?_ ?_
  · refine ge_ppSpec_value F (cx.withVar "S" ((S : Nat) : ℂ)) k a S ?_ ?_ ?_
    · exact valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hkl)
    · exact valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hal)
    · exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  · exact valN_pow _ _ _ _ _ 2 S (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))

/-- `relAct_clears_pp` WITHOUT its `0 < a` hypothesis.  At `a = 0` the pp band is the single wire
`ppBase`, which holds the EMPTY product `ppUpto addr 0 0 = true`, and the trailing `X` clears it —
both loops are empty.  (This is why the block must NOT carry `0 < k`: the circuit is correct at
`k = 0`, and the caller cannot discharge `0 < halfLo(w)` at `w = 1`.) -/
theorem relAct_clears_pp_at_every_k (a addrBase ppBase addr w : Nat)
    (hsep : addrBase + a ≤ ppBase) (p : BasisFn) (hw : w < 2 ^ a)
    (hpp : ∀ S, S < 2 ^ a → p (ppBase + S) = ppUpto addr S a)
    (haddrp : ∀ j, j < a → p (addrBase + j) = Nat.testBit addr j) :
    relAct a addrBase ppBase p (ppBase + w) = false := by
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    have hone : (2 : Nat) ^ 0 = 1 := pow_zero 2
    have hw0 : w = 0 := by omega
    subst hw0
    have hptrue : p ppBase = true := by
      have h := hpp 0 (by omega)
      rw [Nat.add_zero] at h
      rw [h]
      rfl
    have hunf : relAct 0 addrBase ppBase p = update p ppBase (!(p ppBase)) := rfl
    rw [Nat.add_zero, hunf, update_read_eq, hptrue]
    rfl
  · exact relAct_clears_pp a addrBase ppBase addr w hpos hsep p hw hpp haddrp

/-! ## §R4 THE ROW -/

set_option maxHeartbeats 1000000 in
/-- `powerProductRelease` MEETS THE PARSED `spec` BLOCK: the whole power-product band comes back to
`|0⟩` and the address band comes back UNTOUCHED, at the cost of `2^k - k - 1` uniform record bits.

WHERE EACH HYPOTHESIS COMES FROM.  `hKc`/`hABc`/`hPBc` bind the block's own parameters to naturals.
`haddr`, `hdim` and `hcb` are the THREE `requires` conjuncts, verbatim (`ppr_requires_is_the_parse`).
⚠ `hcbd` is **NOT** in the `requires`: it is the gadget's declared record band `c: cb + 2^k - k - 1`
fitting inside `dim`, which `MxLC_ppRelease`'s ledger needs and the block's text never states — and
the three conjuncts do not entail it, since they bound `cb` only from below.  It is a real extra
hypothesis; `ppr_record_band_fits_at_the_witness` shows it is dischargeable, TIGHTLY, at the
witness point, and `ppr_is_satisfiable` exhibits the whole triple under it. -/
theorem ppr_correct (F : Nat) (c : Ctx) (dim k addrBase ppBase cb : Nat)
    (hKc : c.lookupVar "k" = ((k : Nat) : ℂ))
    (hABc : c.lookupVar "addrBase" = ((addrBase : Nat) : ℂ))
    (hPBc : c.lookupVar "ppBase" = ((ppBase : Nat) : ℂ))
    (haddr : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim)
    (hcb : ppBase + 2 ^ k ≤ cb) (hcbd : cb + (2 ^ k - k - 1) ≤ dim) :
    specTriple gePPRelReq geDefs (F + 2) c dim
      (ppReleaseCom dim k addrBase ppBase cb lamCZ) := by
  refine specTriple_of_basis_mixture gePPRelReq geDefs (F + 2) c dim _ pprPre pprPost
    ppr_assumes ppr_ensures rfl ?_
  have h2k : (1 : Nat) ≤ 2 ^ k := Nat.one_le_two_pow
  rw [ppr_binders]
  intro av _hav
  set Fu : Nat := F + 2 with hFu
  set cc : Ctx := c.withVar "a" ((av : Nat) : ℂ) with hcc
  have lK : cc.lookupVar "k" = ((k : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hKc
  have lAB : cc.lookupVar "addrBase" = ((addrBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hABc
  have lPB : cc.lookupVar "ppBase" = ((ppBase : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hPBc
  have lA : cc.lookupVar "a" = ((av : Nat) : ℂ) := by
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have vK : ∀ f, SExpr.evalF geDefs f cc (SExpr.var "k") = ((k : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lK
  have vAB : ∀ f, SExpr.evalF geDefs f cc (SExpr.var "addrBase") = ((addrBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lAB
  have vPB : ∀ f, SExpr.evalF geDefs f cc (SExpr.var "ppBase") = ((ppBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lPB
  have vA : ∀ f, SExpr.evalF geDefs f cc (SExpr.var "a") = ((av : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ lA
  -- the two bands' wire lists
  have hwA : Band.wires geDefs Fu cc pprAddrBand = strideWires addrBase 1 k := by
    rw [pprAddrBand, wires_range_q geDefs Fu cc _ _ addrBase (addrBase + k) (vAB _)
      (valN_add _ _ _ _ _ addrBase k (vAB _) (vK _)), Nat.add_sub_cancel_left]
  have hwPP : Band.wires geDefs Fu cc pprPPBand = strideWires ppBase 1 (2 ^ k) := by
    rw [pprPPBand, wires_range_q geDefs Fu cc _ _ ppBase (ppBase + 2 ^ k) (vPB _)
      (valN_add _ _ _ _ _ ppBase (2 ^ k) (vPB _)
        (valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _) (vK _))), Nat.add_sub_cancel_left]
  have hword : SExpr.evalF geDefs Fu cc pprWordE = ((ppWordN av k : Nat) : ℂ) :=
    ppr_word_value F cc k av lK lA
  -- the basis state the `assumes` prepares
  set g0 : BasisFn := writeBits (strideWires ppBase 1 (2 ^ k)) (ppWordN av k)
      (writeBits (strideWires addrBase 1 k) av (fun _ => false)) with hg0
  have hbasis : basisOf geDefs Fu cc pprPre (fun _ => false) = g0 := by
    show writeBits (Band.wires geDefs Fu cc pprPPBand)
        (toN (SExpr.evalF geDefs Fu cc pprWordE))
        (writeBits (Band.wires geDefs Fu cc pprAddrBand)
          (toN (SExpr.evalF geDefs Fu cc (SExpr.var "a"))) (fun _ => false)) = g0
    rw [hwA, hwPP, valN_toN (vA _), valN_toN hword]
  -- reading the three bands out of it
  have hg0addr : ∀ j, j < k → g0 (addrBase + j) = Nat.testBit av j := by
    intro j hj
    rw [hg0, writeBits_stride_off ppBase 1 (ppWordN av k) (2 ^ k) _ _ (fun i _ => by omega)]
    have h := writeBits_stride_at addrBase 1 av (by omega) k (fun _ => false) j hj
    rwa [Nat.one_mul] at h
  have hg0pp : ∀ S, S < 2 ^ k → g0 (ppBase + S) = ppUpto av S k := by
    intro S hS
    have h := writeBits_stride_at ppBase 1 (ppWordN av k) (by omega) (2 ^ k)
      (writeBits (strideWires addrBase 1 k) av (fun _ => false)) S hS
    rw [Nat.one_mul] at h
    rw [hg0, h, testBit_ppWordN av k S hS]
  have hg0cb : ∀ i, i < 2 ^ k - k - 1 → g0 (cb + i) = false := by
    intro i _
    rw [hg0, writeBits_stride_off ppBase 1 (ppWordN av k) (2 ^ k) _ _ (fun t ht => by omega),
      writeBits_stride_off addrBase 1 av k _ _ (fun t ht => by omega)]
  -- what the release does to those bands
  have hppclear : ∀ w, w < 2 ^ k → relAct k addrBase ppBase g0 (ppBase + w) = false :=
    fun w hw => relAct_clears_pp_at_every_k k addrBase ppBase av w haddr g0 hw hg0pp hg0addr
  have haddrkeep : ∀ j, j < k → relAct k addrBase ppBase g0 (addrBase + j) = Nat.testBit av j := by
    intro j hj
    rw [FixesOn_relAct k addrBase ppBase g0 (addrBase + j) (by omega)]
    exact hg0addr j hj
  -- the ledger
  have hmx := MxLC_ppRelease dim k addrBase ppBase cb lamCZ hdim haddr hcb hcbd
  rw [relBandWidth k] at hmx
  have hchan : c_eval (ppReleaseCom dim k addrBase ppBase cb lamCZ)
      (pureOf dim g0)
      = bandMix dim cb (2 ^ k - k - 1) (relAct k addrBase ppBase g0) := hmx g0 hg0cb
  refine ⟨bandMix dim cb (2 ^ k - k - 1) (relAct k addrBase ppBase g0),
    bandMix_conjT dim cb _ _, ?_, ?_⟩
  · refine bandMix_support dim cb _ (2 ^ k - k - 1) _ ?_
    intro h hh
    refine writer_proj_support geDefs Fu cc dim pprPost rfl h ?_
    intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · obtain ⟨j, hj, hq1, hq2⟩ := writerCells_rangeAt_mem geDefs Fu cc _ _ _ addrBase
        (addrBase + k) av (vAB _) (valN_add _ _ _ _ _ addrBase k (vAB _) (vK _)) (vA _) q h1
      rw [Nat.add_sub_cancel_left] at hj
      refine ⟨by rw [hq1]; omega, ?_⟩
      rw [hq1, hq2, hh (addrBase + j) (by omega)]
      exact haddrkeep j hj
    · obtain ⟨S, hS, hq1, hq2⟩ := writerCells_rangeConst_mem geDefs Fu cc _ _ ppBase
        (ppBase + 2 ^ k) false (vPB _)
        (valN_add _ _ _ _ _ ppBase (2 ^ k) (vPB _)
          (valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _) (vK _))) q h2
      rw [Nat.add_sub_cancel_left] at hS
      refine ⟨by rw [hq1]; omega, ?_⟩
      rw [hq1, hq2, hh (ppBase + S) (by omega)]
      exact hppclear S hS
  · rw [hbasis]
    exact hchan

/-! ## §R5 THE ROW IS ABOUT THE ARTIFACT'S OWN PARSE, AND IT IS NOT VACUOUS -/

/-- the block's obligation over the command `60_GE2021.prog`'s OWN gadget body elaborates and
lowers to.  `pprBody` is `powerProductRelease_defines`' pinned parse (`Resource/Chain.lean`). -/
theorem ppr_row_from_the_parse (F gf : Nat) (c : Ctx) (aenv : ArrEnv) (env venv : VarEnv)
    (dim k addrBase ppBase cb : Nat)
    (eK : (GExpr.var "k").eval env aenv = k)
    (ePB : (GExpr.var "ppBase").eval env aenv = ppBase)
    (eKi : ∀ x : Nat, (GExpr.var "k").eval (("i", x) :: env) aenv = k)
    (eABi : ∀ x : Nat, (GExpr.var "addrBase").eval (("i", x) :: env) aenv = addrBase)
    (ePBi : ∀ x : Nat, (GExpr.var "ppBase").eval (("i", x) :: env) aenv = ppBase)
    (eKs : ∀ x y : Nat, (GExpr.var "k").eval (("S", y) :: ("i", x) :: env) aenv = k)
    (eABs : ∀ x y : Nat, (GExpr.var "addrBase").eval (("S", y) :: ("i", x) :: env) aenv = addrBase)
    (ePBs : ∀ x y : Nat, (GExpr.var "ppBase").eval (("S", y) :: ("i", x) :: env) aenv = ppBase)
    (eCBs : ∀ x y : Nat, (GExpr.var "cb").eval (("S", y) :: ("i", x) :: env) aenv = cb)
    (hKc : c.lookupVar "k" = ((k : Nat) : ℂ))
    (hABc : c.lookupVar "addrBase" = ((addrBase : Nat) : ℂ))
    (hPBc : c.lookupVar "ppBase" = ((ppBase : Nat) : ℂ))
    (haddr : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim)
    (hcb : ppBase + 2 ^ k ≤ cb) (hcbd : cb + (2 ^ k - k - 1) ≤ dim) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (gf + 9) env
          (pprBody (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb"))).toBaseCom
            aenv dim venv 0 = some C
        ∧ specTriple gePPRelReq geDefs (F + 2) c dim C :=
  ⟨ppReleaseCom dim k addrBase ppBase cb lamCZ,
   ppr_body_lower geGadgets dim k addrBase ppBase cb gf _ _ _ _ aenv env venv
     eK ePB eABi ePBi eKi eKs eABs ePBs eCBs,
   ppr_correct F c dim k addrBase ppBase cb hKc hABc hPBc haddr hdim hcb hcbd⟩

/-- the witness context: `k = 2, addrBase = 0, ppBase = 2, cb = 6, dim = 7` — every one of the
THREE `requires` conjuncts TIGHT except `ppBase + 2^k <= dim`, and the UNWRITTEN record-band
condition `cb + (2^k - k - 1) <= dim` tight as well (`6 + 1 = 7`).  At `k = 2` the measured phase has
exactly one trip (`2^2 - 2 - 1 = 1` record bit), so the mixture, the `CZ` fixup and the trailing
`CX`/`X` are all exercised. -/
noncomputable def pprCtx : Ctx :=
  { vars := [("k", ((2 : Nat) : ℂ)), ("addrBase", ((0 : Nat) : ℂ)),
             ("ppBase", ((2 : Nat) : ℂ)), ("cb", ((6 : Nat) : ℂ)),
             ("dim", ((7 : Nat) : ℂ))] }

/-- the `assumes` band is NOT the all-zero state: at `k = 2, a = 3` the power-product word is
`15`, and at `a = 0` it is `1`.  So the row is not the trivial claim that `|0⟩` stays `|0⟩`. -/
theorem ppr_assumes_is_not_zero : ppWordN 3 2 = 15 ∧ ppWordN 0 2 = 1 := by
  constructor <;> rfl

/-- ANTI-VACUITY.  The `requires` is satisfiable, and the whole `specTriple` column holds at that
point over the command the artifact's own body lowers to. -/
theorem ppr_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 7,
      (elabAt geGadgets [] (0 + 9) [("k", 2), ("addrBase", 0), ("ppBase", 2), ("cb", 6)]
          (pprBody (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb"))).toBaseCom
            [] 7 [("k", 2), ("addrBase", 0), ("ppBase", 2), ("cb", 6)] 0 = some C
        ∧ specTriple gePPRelReq geDefs (F + 2) pprCtx 7 C := by
  refine ppr_row_from_the_parse F 0 pprCtx []
    [("k", 2), ("addrBase", 0), ("ppBase", 2), ("cb", 6)]
    [("k", 2), ("addrBase", 0), ("ppBase", 2), ("cb", 6)] 7 2 0 2 6
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    ?_ ?_ ?_ (by omega) (by norm_num) (by norm_num) (by norm_num) <;>
  simp [pprCtx, Ctx.lookupVar]

/-- ANTI-VACUITY, THE OTHER HALF: the block's OWN PARSED `requires` HOLDS at the witness point.
At `dim = 0` it does not — `ppBase + 2^k ≤ dim` fails — which is exactly why every band bound is a
guarded `requires` conjunct and not a free-floating side condition.

⚠ IT IS THE THREE CONJUNCTS AND NOTHING MORE.  The gadget's declared record band contributes NO
conjunct here — `SpecBlock` has no record-band field — which is exactly why `ppr_correct` must take
`hcbd` as an extra hypothesis.  See `ppr_record_band_fits_at_the_witness`. -/
theorem ppr_requires_holds (F : Nat) :
    SProp'.holds geDefs (F + 2) pprCtx gePPRelReq.requires := by
  have lK : pprCtx.lookupVar "k" = ((2 : Nat) : ℂ) := by simp [pprCtx, Ctx.lookupVar]
  have lAB : pprCtx.lookupVar "addrBase" = ((0 : Nat) : ℂ) := by simp [pprCtx, Ctx.lookupVar]
  have lPB : pprCtx.lookupVar "ppBase" = ((2 : Nat) : ℂ) := by simp [pprCtx, Ctx.lookupVar]
  have lCB : pprCtx.lookupVar "cb" = ((6 : Nat) : ℂ) := by simp [pprCtx, Ctx.lookupVar]
  have lD : pprCtx.lookupVar "dim" = ((7 : Nat) : ℂ) := by simp [pprCtx, Ctx.lookupVar]
  have vK := valN_var geDefs (F + 2) pprCtx "k" 2 lK
  have vAB := valN_var geDefs (F + 2) pprCtx "addrBase" 0 lAB
  have vPB := valN_var geDefs (F + 2) pprCtx "ppBase" 2 lPB
  have vCB := valN_var geDefs (F + 2) pprCtx "cb" 6 lCB
  have vD := valN_var geDefs (F + 2) pprCtx "dim" 7 lD
  have vPow : SExpr.evalF geDefs (F + 2) pprCtx ((SExpr.lit 2).pow (SExpr.var "k"))
      = ((4 : Nat) : ℂ) := valN_pow geDefs (F + 2) pprCtx _ _ 2 2 (valN_lit _ _ _ _) vK
  have vA : SExpr.evalF geDefs (F + 2) pprCtx ((SExpr.var "addrBase").add (SExpr.var "k"))
      = ((2 : Nat) : ℂ) := valN_add geDefs (F + 2) pprCtx _ _ 0 2 vAB vK
  have vP : SExpr.evalF geDefs (F + 2) pprCtx
      ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "k"))) = ((6 : Nat) : ℂ) :=
    valN_add geDefs (F + 2) pprCtx _ _ 2 4 vPB vPow
  refine ⟨?_, ?_, ?_⟩
  · show (toI (SExpr.evalF geDefs (F + 2) pprCtx ((SExpr.var "addrBase").add (SExpr.var "k"))))
        ≤ toI (SExpr.evalF geDefs (F + 2) pprCtx (SExpr.var "ppBase"))
    rw [← toI_of_natCast_eq vA, ← toI_of_natCast_eq vPB]
  · show (toI (SExpr.evalF geDefs (F + 2) pprCtx
        ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "k")))))
        ≤ toI (SExpr.evalF geDefs (F + 2) pprCtx (SExpr.var "dim"))
    rw [← toI_of_natCast_eq vP, ← toI_of_natCast_eq vD]
    all_goals norm_num
  · show (toI (SExpr.evalF geDefs (F + 2) pprCtx
        ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "k")))))
        ≤ toI (SExpr.evalF geDefs (F + 2) pprCtx (SExpr.var "cb"))
    rw [← toI_of_natCast_eq vP, ← toI_of_natCast_eq vCB]

/-- ⚠⚠ **THE FOURTH CONDITION `ppr_correct` NEEDS IS NOT IN THE `requires` TEXT.**  The ledger
`MxLC_ppRelease` needs the gadget's DECLARED record band `c: cb + 2^k - k - 1` to fit inside `dim`
— `cb + (2^k - k - 1) ≤ dim` — and `ppr_requires_is_the_parse` shows the block states only THREE
conjuncts, none of which entails it: they bound `cb` from BELOW (`ppBase + 2^k ≤ cb`) and say
nothing about where the record band ENDS.  So `hcbd` is a genuine extra hypothesis of the row,
not a restatement of the parse.

Per the house rule that a guard is only half a fix, this says it is DISCHARGEABLE: at the witness
point the declared band ends at exactly `dim`, so `hcbd` is TIGHT there rather than vacuously
generous.  `ppr_is_satisfiable` then exhibits the whole triple under it. -/
theorem ppr_record_band_fits_at_the_witness (F : Nat) :
    toI (SExpr.evalF geDefs (F + 2) pprCtx
        ((((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "k"))).sub (SExpr.var "k")).sub
          (SExpr.lit 1)))
      ≤ toI (SExpr.evalF geDefs (F + 2) pprCtx (SExpr.var "dim")) := by
  have lK : pprCtx.lookupVar "k" = ((2 : Nat) : ℂ) := by simp [pprCtx, Ctx.lookupVar]
  have lCB : pprCtx.lookupVar "cb" = ((6 : Nat) : ℂ) := by simp [pprCtx, Ctx.lookupVar]
  have lD : pprCtx.lookupVar "dim" = ((7 : Nat) : ℂ) := by simp [pprCtx, Ctx.lookupVar]
  have vK := valN_var geDefs (F + 2) pprCtx "k" 2 lK
  have vCB := valN_var geDefs (F + 2) pprCtx "cb" 6 lCB
  have vD := valN_var geDefs (F + 2) pprCtx "dim" 7 lD
  have vPow : SExpr.evalF geDefs (F + 2) pprCtx ((SExpr.lit 2).pow (SExpr.var "k"))
      = ((4 : Nat) : ℂ) := valN_pow geDefs (F + 2) pprCtx _ _ 2 2 (valN_lit _ _ _ _) vK
  have vC : SExpr.evalF geDefs (F + 2) pprCtx
      ((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "k"))) = ((10 : Nat) : ℂ) :=
    valN_add geDefs (F + 2) pprCtx _ _ 6 4 vCB vPow
  have vC2 : SExpr.evalF geDefs (F + 2) pprCtx
      (((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "k"))).sub (SExpr.var "k"))
      = ((8 : Nat) : ℂ) := valN_sub geDefs (F + 2) pprCtx _ _ 10 2 vC vK (by omega)
  have vC3 : SExpr.evalF geDefs (F + 2) pprCtx
      ((((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "k"))).sub (SExpr.var "k")).sub
        (SExpr.lit 1)) = ((7 : Nat) : ℂ) :=
    valN_sub geDefs (F + 2) pprCtx _ _ 8 1 vC2 (valN_lit _ _ _ _) (by omega)
  rw [← toI_of_natCast_eq vC3, ← toI_of_natCast_eq vD]

/-! ## §R6 THE RESOURCE COLUMN — from the SAME parsed block

`powerProductRelease_elab_cost` (`Resource/Chain.lean`) already prices the artifact's own
`Circ.call` at `ppReleaseCost k = { cliff := 5*(2^k - k - 1) + k + 1, meas := 2^k - k - 1 }` with
NO hypothesis on `k`.  What was missing was the other half: that the block's `resource` line
DENOTES those numbers. -/

open FormalRV.Audit.GidneyEkera2021.ResourceProof
  (ppReleaseCost powerProductRelease_elab_cost cliffPPRelease_value_gen measPPRelease_value_gen)

theorem ppr_resource_is_the_parse : gePPRelReq.resource =
    [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
     (ResKey.clifford, SExpr.app "cliffPPRelease" [SExpr.var "k"]),
     (ResKey.rot, SExpr.lit 0),
     (ResKey.meas, SExpr.app "measPPRelease" [SExpr.var "k"])] := rfl

/-- ANTI-VACUITY for the cost column: `specCostOK` is `∀ (k,v) ∈ b.resource`, so an EMPTY list
would hold of every cost. -/
theorem ppr_resource_is_not_empty : gePPRelReq.resource ≠ [] := by
  rw [ppr_resource_is_the_parse]; simp

theorem ppr_specCostOK (F : Nat) (c : Ctx) (k : Nat)
    (hk : c.lookupVar "k" = ((k : Nat) : ℂ)) :
    specCostOK gePPRelReq geDefs (F + 2) c (ppReleaseCost k) := by
  intro key val hmem
  rw [ppr_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 5 * (2 ^ k - k - 1) + k + 1)
      (cliffPPRelease_value_gen F c (SExpr.var "k") k (by rw [evalF_var_any]; exact hk))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 2 ^ k - k - 1)
      (measPPRelease_value_gen F c (SExpr.var "k") k (by rw [evalF_var_any]; exact hk))

/-- THE NEGATIVE CONTROL — the column can REFUSE a wrong Clifford count. -/
theorem ppr_resource_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Nat)
    (hk : c.lookupVar "k" = ((k : Nat) : ℂ)) (cost : Cost)
    (hne : cost.cliff ≠ 5 * (2 ^ k - k - 1) + k + 1) :
    ¬ specCostOK gePPRelReq geDefs (F + 2) c cost := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "cliffPPRelease" [SExpr.var "k"])
      ∈ gePPRelReq.resource := by
    rw [ppr_resource_is_the_parse]; simp
  have h2 : ((cost.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF geDefs (F + 2) c (SExpr.app "cliffPPRelease" [SExpr.var "k"])) :=
    h _ _ hmem
  have h3 : ((5 * (2 ^ k - k - 1) + k + 1 : Nat) : ℤ)
      = toI (SExpr.evalF geDefs (F + 2) c (SExpr.app "cliffPPRelease" [SExpr.var "k"])) :=
    toI_of_natCast_eq
      (cliffPPRelease_value_gen F c (SExpr.var "k") k (by rw [evalF_var_any]; exact hk))
  exact hne (by exact_mod_cast h2.trans h3.symm)

/-- BOTH HALVES, AT ONE `k`: the artifact's own call prices to `ppReleaseCost k`, and the block's
`resource` line denotes exactly that. -/
theorem ppr_resource_column (F gf : Nat) (c : Ctx) (k : Nat) (aenv : ArrEnv) (eenv lenv : VarEnv)
    (kE aE pE cE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hkE : kE.eval eenv aenv = k)
    (hk : c.lookupVar "k" = ((k : Nat) : ℂ)) :
    (elabAt geGadgets aenv (gf + 10) eenv
        (Circ.call "powerProductRelease" [kE, aE, pE, cE] m)).costN? 0 lenv aenv
        = some (ppReleaseCost k)
      ∧ specCostOK gePPRelReq geDefs (F + 2) c (ppReleaseCost k) :=
  ⟨powerProductRelease_elab_cost eenv lenv gf kE aE pE cE m hm k hkE, ppr_specCostOK F c k hk⟩

end FormalRV.Audit.GidneyEkera2021.SemanticProof

/-! ## THE GATE — every theorem in this file, axiom-checked -/

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPRelReq_is_a_full_triple
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.pprBody_eq_ppRelBody
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_cell_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_inner_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_outer_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_undo_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_body_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.bitsFold_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.bitsFold_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.testBit_bitsFold
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.testBit_ppWordN
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_binders
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_assumes
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_ensures
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_qWidth
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_unit
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_word_value
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.relAct_clears_pp_at_every_k
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_correct
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_row_from_the_parse
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_assumes_is_not_zero
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_is_satisfiable
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_requires_is_the_parse
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_requires_holds
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_record_band_fits_at_the_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_resource_is_the_parse
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_resource_is_not_empty
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_specCostOK
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_resource_refutes_a_wrong_clifford
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_resource_column
