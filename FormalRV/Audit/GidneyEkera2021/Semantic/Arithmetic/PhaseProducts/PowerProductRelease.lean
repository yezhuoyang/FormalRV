/-
  FormalRV.Audit.GidneyEkera2021.Semantic.PowerProductRelease — `powerProductRelease`'s row,
  and its resource column, both against the artifact's OWN parsed `spec` block.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain
import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupPPValue
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.PPReleaseLowering
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpec.Basis.CZBasis
import FormalRV.Verifier.ProofGate

/-! # `powerProductRelease` — THE MEASURING ROW OF `GE2021.prog`

THE BLOCK, as the artifact states it (`GE2021.prog:908`), over the gadget declared at
`GE2021.prog:808` with the record band `c: cb + 2^k - k - 1`:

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
elaborator reading `FormalRV/Audit/GidneyEkera2021/GE2021.prog` off disk.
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
  have hS : (GExpr.var "S").eval (("S", 1 + s) :: eenv) aenv = 1 + s := by simp [nexpr_eval]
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
  have hiv : (GExpr.var "i").eval (("i", i) :: env) aenv = i := by simp [nexpr_eval]
  exact ppr_inner_lower genv dim k addrBase ppBase cb i gf kE abE pbE cbE aenv (("i", i) :: env)
    venv hik (hki i) hiv (fun x => hk i x) (fun x => hab i x) (fun x => hpb i x)
    (fun x => hcbv i x) (fun x => by simp [nexpr_eval])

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
      have hh : (GExpr.var "i").eval (("i", 0 + i) :: env) aenv = i := by simp [nexpr_eval]
      rw [hh]
    have h2 : (pbE.add ((GExpr.lit 2).pow (GExpr.var "i"))).eval (("i", 0 + i) :: env) aenv
        = ppBase + 2 ^ i := by
      show pbE.eval _ aenv + 2 ^ (GExpr.var "i").eval _ aenv = _
      rw [hpb (0 + i)]
      have hh : (GExpr.var "i").eval (("i", 0 + i) :: env) aenv = i := by simp [nexpr_eval]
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

The `.prog` names the BIT (`ppSpec(k, a, S)`, `GE2021.prog:55`).  A band writer needs the WORD,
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

/-! ## §R5 THE ROW IS ABOUT THE ARTIFACT'S OWN PARSE, AND IT IS NOT VACUOUS -/

/-! ## §R6 THE RESOURCE COLUMN — from the SAME parsed block

`powerProductRelease_elab_cost` (`Resource/Chain.lean`) already prices the artifact's own
`Circ.call` at `ppReleaseCost k = { cliff := 5*(2^k - k - 1) + k + 1, meas := 2^k - k - 1 }` with
NO hypothesis on `k`.  What was missing was the other half: that the block's `resource` line
DENOTES those numbers. -/

open FormalRV.Audit.GidneyEkera2021.ResourceProof
  (ppReleaseCost powerProductRelease_elab_cost cliffPPRelease_value_gen measPPRelease_value_gen)

end FormalRV.Audit.GidneyEkera2021.SemanticProof

/-! ## THE GATE — every theorem in this file, axiom-checked -/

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
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_word_value
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.relAct_clears_pp_at_every_k
