/-

  FormalRV.QParamSpec.CorpusMeasAdder — ★★★★ **`30_MeasAdder.prog`, BOUND TO LEAN.**



  ★ The corpus's largest uniform block: 12 gadgets, 13 spec blocks.  **10 of the 13 are proved

  here** — §6–§11 are the six `basis → basis` rows, and §12–§16 are FOUR MEASURING rows.



  ⚠⚠ **THE "13 OF 13 ARE `basis → basis`" LINE THIS HEADER USED TO CARRY WAS WRONG**, and §12

  is why: `MeasAdderState.StL_release_refuted` PROVES that a release cell has no basis-function

  ledger entry, so `gidneyMeasLastRev`, `gidneyMeasInteriorRev`, `gidneyMeasFirstRev` and

  `measANDNRelease` are OUT of `CorpusRail.specTriple_of_basis_relabel`'s scope as a matter of

  fact, not of effort.  `scripts/survey_basis_rows.py` now reads this file as 6 basis + 7

  phase/measuring; run it rather than trusting a number written down here.



  ⚠ A corpus of `qparmspec_def`s with no theorem about them is

  `a-green-module-can-be-dead-only-a-consumer-reveals-it` — the parse is not the proof.  The pins

  are `rfl`, so they at least fail loudly if the `.prog` drifts.



  ⚠⚠ The `define` table here is DEEP — `flip`/`xorInto`/`cxV` call each other, and `.app` is the

  only fuel-consuming arm, so any row mentioning them must carry `fuel + k` for `k` at least the

  call depth (`recursive-defines-are-fuel-bounded`).  Read them through `CorpusRail` §3.



  No `sorry`, no `axiom`, no `native_decide`.

-/

import FormalRV.QParamSpec.Corpus.Rail

import FormalRV.QParamSpec.QParamFromProg

import FormalRV.QParamSpec.FromProg

-- ⚠ §12–§16 (the four MEASURING rows) need the release calculus, which this lane did not reach
-- before: `mxInto_chan_mixture` / `maFix*` / `mxInto_output_not_pureOf` live in `MeasAdderState`,
-- and `OneAt` / `zeroAt_release_cell` / `projAt_conj_*` in `MeasAdderAncilla`.
-- `release-calculus-exists-do-not-rebuild-it` — these are IMPORTED, never re-derived.
-- `Corpus/Primer/Proof.lean` already sets the precedent by importing `MeasAdderAncilla` for its
-- release row; this is the same move one file lower.  No cycle: neither module reaches `Corpus/`.
-- ⚠ `FormalRV.QParamSpec.MeasAdder` is deliberately NOT imported — see the note in §16d.
import FormalRV.QParamSpec.MeasAdderState

import FormalRV.QParamSpec.MeasAdderAncilla

import FormalRV.QPE.ControlledGates



namespace FormalRV.QParamSpec.CorpusMeasAdder



open FormalRV.QParamSpec.QParamSpec

open FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.Shor.Program.GateLang

open FormalRV.Framework

open FormalRV.QParamSpec.CorpusRail



/-! ## §1 THE PROGRAM AND SPEC HALVES, FROM THE FILE -/



-- ★★★★★ UNBLOCKED 2026-08-22 by `bea24fc0` (`Circ.rebaseRecArgs`): a program-level record-base
-- ARGUMENT is a SURFACE offset, and the elaborator adds the caller's surface base.  The checker had
-- implemented the legacy absolute reading and refused this file; `parseChecked` is now 6/6.
prog_env maGadgets from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"
qparmspec_defs maDefs from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"



/-! ## §2 THE THIRTEEN BLOCKS -/



qparmspec_def maMeasAdderReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "measAdder"

qparmspec_def maGidneyAddMeasuredReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyAddMeasured"

qparmspec_def maGidneyForwardReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyForward"

qparmspec_def maGidneyForwardPropReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyForwardProp"

qparmspec_def maGidneyInteriorReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyInterior"

qparmspec_def maGidneyFirstReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyFirst"

qparmspec_def maGidneyLastReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyLast"

qparmspec_def maFinalCxCascadeReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "finalCxCascade"

qparmspec_def maGidneyMeasReverseReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyMeasReverse"

qparmspec_def maGidneyMeasLastRevReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyMeasLastRev"

qparmspec_def maGidneyMeasInteriorRevReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyMeasInteriorRev"

qparmspec_def maGidneyMeasFirstRevReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "gidneyMeasFirstRev"

qparmspec_def maMeasANDNReleaseReq from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog" for "measANDNRelease"



/-! ## §3 ★★★ THE PINS — every block is really present, and every gadget parsed



⚠ `isSome`, not a shape: a `qparmspec_def` that found nothing would still elaborate.  These are the

cheapest facts that go RED if a block is renamed or deleted in the `.prog`. -/




theorem maGadgets_count : maGadgets.length = 12 := rfl
theorem maDefs_nonempty : maDefs ≠ [] := by decide



theorem maMeasAdderReq_present : (maMeasAdderReq.assumes.isSome && maMeasAdderReq.ensures.isSome) = true := rfl

theorem maGidneyAddMeasuredReq_present : (maGidneyAddMeasuredReq.assumes.isSome && maGidneyAddMeasuredReq.ensures.isSome) = true := rfl

theorem maGidneyForwardReq_present : (maGidneyForwardReq.assumes.isSome && maGidneyForwardReq.ensures.isSome) = true := rfl

theorem maGidneyForwardPropReq_present : (maGidneyForwardPropReq.assumes.isSome && maGidneyForwardPropReq.ensures.isSome) = true := rfl

theorem maGidneyInteriorReq_present : (maGidneyInteriorReq.assumes.isSome && maGidneyInteriorReq.ensures.isSome) = true := rfl

theorem maGidneyFirstReq_present : (maGidneyFirstReq.assumes.isSome && maGidneyFirstReq.ensures.isSome) = true := rfl

theorem maGidneyLastReq_present : (maGidneyLastReq.assumes.isSome && maGidneyLastReq.ensures.isSome) = true := rfl

theorem maFinalCxCascadeReq_present : (maFinalCxCascadeReq.assumes.isSome && maFinalCxCascadeReq.ensures.isSome) = true := rfl

theorem maGidneyMeasReverseReq_present : (maGidneyMeasReverseReq.assumes.isSome && maGidneyMeasReverseReq.ensures.isSome) = true := rfl

theorem maGidneyMeasLastRevReq_present : (maGidneyMeasLastRevReq.assumes.isSome && maGidneyMeasLastRevReq.ensures.isSome) = true := rfl

theorem maGidneyMeasInteriorRevReq_present : (maGidneyMeasInteriorRevReq.assumes.isSome && maGidneyMeasInteriorRevReq.ensures.isSome) = true := rfl

theorem maGidneyMeasFirstRevReq_present : (maGidneyMeasFirstRevReq.assumes.isSome && maGidneyMeasFirstRevReq.ensures.isSome) = true := rfl

theorem maMeasANDNReleaseReq_present : (maMeasANDNReleaseReq.assumes.isSome && maMeasANDNReleaseReq.ensures.isSome) = true := rfl



/-! ## §4 ★★★ THE `define` TABLE, PINNED — the integer model of the gates

⚠⚠ These six `define`s ARE the specification of what this file's gadgets do.  `vFirst` is literally
the body of `gidneyFirst` (`CCX(0,1,2); CX(2,3); CX(2,4)`) written as arithmetic on the register-as-
a-number.  So a row here is proved by showing the CIRCUIT's basis action equals the DEFINE's value —
and `CorpusRail` §7 (`flip_eq_xor`) is the bridge that makes the two comparable at all.

★ `rfl`, so these pin the FILE's bodies.  If a `define` drifts, these break before any row does.
⚠ An unresolved `define` evaluates to `0` silently, so a row must be stated against `maDefs` — the
`qparmspec_defs` parse of this same file — never against `[]`.

★ Reduced through `flip_eq_xor`, the model is exactly the gates:
      `cxV(u,w,x)     = if testBit x u then x ^^^ 2^w else x`
      `ccxV(u,v,w,x)  = if testBit x u && testBit x v then x ^^^ 2^w else x` -/

theorem bit_lookup : maDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem flip_lookup : maDefs.find? (fun p => p.1 == "flip")
    = some ("flip", { params := ["x","k"],
                      body := SExpr.iteCmp CmpOp.eq (SExpr.app "bit" [.var "x", .var "k"]) (.lit 1)
                                (SExpr.sub (.var "x") (SExpr.pow (.lit 2) (.var "k")))
                                (SExpr.add (.var "x") (SExpr.pow (.lit 2) (.var "k"))) }) := rfl

theorem xorInto_lookup : maDefs.find? (fun p => p.1 == "xorInto")
    = some ("xorInto", { params := ["x","k","v"],
                         body := SExpr.iteCmp CmpOp.eq (.var "v") (.lit 1)
                                   (SExpr.app "flip" [.var "x", .var "k"]) (.var "x") }) := rfl

theorem cxV_lookup : maDefs.find? (fun p => p.1 == "cxV")
    = some ("cxV", { params := ["u","w","x"],
                     body := SExpr.app "xorInto"
                               [.var "x", .var "w", SExpr.app "bit" [.var "x", .var "u"]] }) := rfl

theorem ccxV_lookup : maDefs.find? (fun p => p.1 == "ccxV")
    = some ("ccxV", { params := ["u","v","w","x"],
                      body := SExpr.app "xorInto"
                                [.var "x", .var "w",
                                 SExpr.mul (SExpr.app "bit" [.var "x", .var "u"])
                                           (SExpr.app "bit" [.var "x", .var "v"])] }) := rfl

theorem vFirst_lookup : maDefs.find? (fun p => p.1 == "vFirst")
    = some ("vFirst", { params := ["x"],
                        body := SExpr.app "cxV" [.lit 2, .lit 4,
                                  SExpr.app "cxV" [.lit 2, .lit 3,
                                    SExpr.app "ccxV" [.lit 0, .lit 1, .lit 2, .var "x"]]] }) := rfl


open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo

/-! ## §4b ★★★ THE CELL MODEL — `cxV`/`ccxV` as Nat functions, and their BITS

★ Named so a row can talk about the value; PINNED to the parse by `ma_cxV_value`/`ma_ccxV_value`
below, so this is not a second model of the gates — it is the file's own `define`, read. -/

def cxNat (u w x : Nat) : Nat := if Nat.testBit x u then x ^^^ 2 ^ w else x

def ccxNat (u v w x : Nat) : Nat :=
  if Nat.testBit x u && Nat.testBit x v then x ^^^ 2 ^ w else x

theorem testBit_cxNat (u w x j : Nat) :
    Nat.testBit (cxNat u w x) j = (Nat.testBit x j ^^ (Nat.testBit x u && decide (w = j))) := by
  unfold cxNat
  cases h : Nat.testBit x u
  · simp [h]
  · simp [h, Nat.testBit_xor, Nat.testBit_two_pow]

theorem testBit_ccxNat (u v w x j : Nat) :
    Nat.testBit (ccxNat u v w x) j
      = (Nat.testBit x j ^^ ((Nat.testBit x u && Nat.testBit x v) && decide (w = j))) := by
  unfold ccxNat
  cases h : (Nat.testBit x u && Nat.testBit x v)
  · simp [h]
  · simp [h, Nat.testBit_xor, Nat.testBit_two_pow]

/-! ## §4c ★★★★★ THE CELL ACTIONS, AND WHY THEY ARE THE SAME OBJECT AS `cxNat`/`ccxNat`

⚠ `c_eval_cx_basis` hands back `update f t (xor (f t) (f c))` and the corpus's `define` hands back
`cxNat c t x`.  Naming the first makes the two SPELLINGS of one gate line up syntactically, and the
band lemmas below are then the ONE bridge between them — `CorpusRail` §9c does the work.

★ THE PAYOFF: a straight-line band row stops open-coding a `funext` + case split per gadget.
⚠ `gidneyFirst_correct` (§6) and `gidneyInterior_correct` (§7) predate these and still carry their
own `hfin` blocks; `vFirstAct_band` / `vIntAct_band` in §10 are exactly those blocks, factored.
Refolding §6/§7 onto them is the obvious next simplification and is NOT done here. -/

/-- the basis action of one `CX c → t`, named so it matches `c_eval_cx_basis`'s output. -/
def cxAct (cw tw : Nat) (f : BasisFn) : BasisFn := update f tw (xor (f tw) (f cw))

/-- the basis action of one `CCX a b → t`. -/
def ccxAct (a b tw : Nat) (f : BasisFn) : BasisFn := update f tw (xor (f tw) (f a && f b))

/-- ★★★★★ **A `CX` ON A CONTIGUOUS BAND IS `cxNat` ON THE VALUE.**  Both wires must be INSIDE the
    band — outside it the band write is `false` and the gate would read a wire the value does not
    own. -/
theorem cxAct_band (W cw tw v : Nat) (hc : cw < W) (ht : tw < W) :
    cxAct cw tw (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (cxNat cw tw v) (fun _ => false) := by
  have hval : xor (writeBits (List.range W) v (fun _ => false) tw)
                  (writeBits (List.range W) v (fun _ => false) cw)
      = Nat.testBit (cxNat cw tw v) tw := by
    rw [writeBits_range, if_pos ht, writeBits_range, if_pos hc, testBit_cxNat]
    simp
  show update _ tw _ = _
  rw [hval]
  exact update_writeBits_range W tw v (cxNat cw tw v) ht
    (fun j hj => by rw [testBit_cxNat, decide_eq_false (fun h => hj h.symm)]; simp)

/-- ★★★★★ …and a `CCX` on a contiguous band is `ccxNat` on the value. -/
theorem ccxAct_band (W a b tw v : Nat) (ha : a < W) (hb : b < W) (ht : tw < W) :
    ccxAct a b tw (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (ccxNat a b tw v) (fun _ => false) := by
  have hval : xor (writeBits (List.range W) v (fun _ => false) tw)
                  ((writeBits (List.range W) v (fun _ => false) a)
                    && (writeBits (List.range W) v (fun _ => false) b))
      = Nat.testBit (ccxNat a b tw v) tw := by
    rw [writeBits_range, if_pos ht, writeBits_range, if_pos ha, writeBits_range, if_pos hb,
        testBit_ccxNat]
    simp
  show update _ tw _ = _
  rw [hval]
  exact update_writeBits_range W tw v (ccxNat a b tw v) ht
    (fun j hj => by rw [testBit_ccxNat, decide_eq_false (fun h => hj h.symm)]; simp)

/-! ## the FIVE bits of `vFirst` — the arithmetic side of the gidneyFirst row.
    Circuit side is `CCX(0,1,2); CX(2,3); CX(2,4)`, i.e.
      wire2 ↦ b2 ⊕ (b0∧b1),  wire3 ↦ b3 ⊕ wire2',  wire4 ↦ b4 ⊕ wire2'. -/

/-- the five bits, all by ONE tactic: expose the cells with `simp only`, generalise the five input
    bits to free `Bool`s, and the remainder is a 32-case Bool identity. -/
macro "vfirst_bits " v:ident : tactic =>
  `(tactic|
    (simp only [testBit_cxNat, testBit_ccxNat]
     generalize Nat.testBit $v 0 = b0
     generalize Nat.testBit $v 1 = b1
     generalize Nat.testBit $v 2 = b2
     generalize Nat.testBit $v 3 = b3
     generalize Nat.testBit $v 4 = b4
     revert b0 b1 b2 b3 b4
     decide))

theorem vFirst_bit0 (x : Nat) :
    Nat.testBit (cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 x))) 0 = Nat.testBit x 0 := by
  vfirst_bits x

theorem vFirst_bit1 (x : Nat) :
    Nat.testBit (cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 x))) 1 = Nat.testBit x 1 := by
  vfirst_bits x

theorem vFirst_bit2 (x : Nat) :
    Nat.testBit (cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 x))) 2
      = (Nat.testBit x 2 ^^ (Nat.testBit x 0 && Nat.testBit x 1)) := by
  vfirst_bits x

theorem vFirst_bit3 (x : Nat) :
    Nat.testBit (cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 x))) 3
      = (Nat.testBit x 3 ^^ (Nat.testBit x 2 ^^ (Nat.testBit x 0 && Nat.testBit x 1))) := by
  vfirst_bits x

theorem vFirst_bit4 (x : Nat) :
    Nat.testBit (cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 x))) 4
      = (Nat.testBit x 4 ^^ (Nat.testBit x 2 ^^ (Nat.testBit x 0 && Nat.testBit x 1))) := by
  vfirst_bits x

/-- ★ wires 5 and above are UNTOUCHED — the row needs this for `k ∉ {0,1,2,3,4}`. -/
theorem vFirst_bit_high (x j : Nat) (hj : 5 ≤ j) :
    Nat.testBit (cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 x))) j = Nat.testBit x j := by
  simp only [testBit_cxNat, testBit_ccxNat]
  rw [decide_eq_false (by omega : ¬ (2 = j)), decide_eq_false (by omega : ¬ (3 = j)),
      decide_eq_false (by omega : ¬ (4 = j))]
  simp


/-! ## §5 the six defines, as VALUES -/

theorem ma_bit_unfold (F : Nat) (c : Ctx) (A K : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "bit" [A, K])
      = SExpr.evalF maDefs F
          { c with vars := [("e", SExpr.evalF maDefs F c A),
                            ("k", SExpr.evalF maDefs F c K)] ++ c.vars }
          (SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2)) := by
  conv_lhs => rw [SExpr.evalF]
  rw [bit_lookup]
  rfl

theorem ma_bit_value (F : Nat) (c : Ctx) (A K : SExpr) (a k : Nat)
    (ha : SExpr.evalF maDefs F c A = (a : ℂ))
    (hk : SExpr.evalF maDefs F c K = (k : ℂ)) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "bit" [A, K])
      = ((if Nat.testBit a k then 1 else 0 : Nat) : ℂ) := by
  rw [ma_bit_unfold, ha, hk]
  set c' : Ctx := { c with vars := [("e", (a:ℂ)), ("k", (k:ℂ))] ++ c.vars } with hc'
  have he : SExpr.evalF maDefs F c' (SExpr.var "e") = (a : ℂ) := valN_var _ _ _ _ _ rfl
  have hkk : SExpr.evalF maDefs F c' (SExpr.var "k") = (k : ℂ) := valN_var _ _ _ _ _ rfl
  rw [valN_mod maDefs F c' _ _ (a / 2 ^ k) 2
        (valN_shr maDefs F c' _ _ a k he hkk) (valN_lit _ _ _ _) (by norm_num)]
  rw [div_mod_two_eq_bit]

theorem ma_flip_unfold (F : Nat) (c : Ctx) (X K : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "flip" [X, K])
      = SExpr.evalF maDefs F
          { c with vars := [("x", SExpr.evalF maDefs F c X),
                            ("k", SExpr.evalF maDefs F c K)] ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (SExpr.app "bit" [.var "x", .var "k"]) (.lit 1)
            (SExpr.sub (.var "x") (SExpr.pow (.lit 2) (.var "k")))
            (SExpr.add (.var "x") (SExpr.pow (.lit 2) (.var "k")))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [flip_lookup]
  rfl

/-- ★★★ the corpus's ARITHMETIC flip IS bitwise XOR — `CorpusRail.flip_eq_xor` is the bridge, and
    the `true` branch is where `valN_sub`'s `2^k ≤ x` side condition is discharged. -/
theorem ma_flip_value (F : Nat) (c : Ctx) (X K : SExpr) (x k : Nat)
    (hx : SExpr.evalF maDefs (F+1) c X = (x : ℂ))
    (hk : SExpr.evalF maDefs (F+1) c K = (k : ℂ)) :
    SExpr.evalF maDefs (F+2) c (SExpr.app "flip" [X, K]) = ((x ^^^ 2 ^ k : Nat) : ℂ) := by
  rw [ma_flip_unfold (F+1) c X K, hx, hk]
  set c' : Ctx := { c with vars := [("x", (x:ℂ)), ("k", (k:ℂ))] ++ c.vars } with hc'
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvk : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "k") = (k : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hpow : SExpr.evalF maDefs (F+1) c' (SExpr.pow (.lit 2) (.var "k")) = ((2 ^ k : Nat) : ℂ) :=
    valN_pow maDefs (F+1) c' _ _ 2 k (valN_lit _ _ _ _) (hvk (F+1))
  refine valN_iteCmp_eq maDefs (F+1) c' _ _ _ _
    (if Nat.testBit x k then 1 else 0) 1 (x ^^^ 2 ^ k)
    (ma_bit_value F c' (.var "x") (.var "k") x k (hvx F) (hvk F))
    (valN_lit _ _ _ _) ?_ ?_
  · intro hcond
    have hb : Nat.testBit x k = true := by
      by_cases h : Nat.testBit x k
      · exact h
      · simp [h] at hcond
    rw [valN_sub maDefs (F+1) c' _ _ x (2 ^ k) (hvx (F+1)) hpow
          (two_pow_le_of_testBit x k hb)]
    have hfx := flip_eq_xor x k
    rw [hb, if_pos rfl] at hfx
    rw [hfx]
  · intro hcond
    have hb : Nat.testBit x k = false := by
      by_cases h : Nat.testBit x k
      · simp [h] at hcond
      · simpa using h
    rw [valN_add maDefs (F+1) c' _ _ x (2 ^ k) (hvx (F+1)) hpow]
    have hfx := flip_eq_xor x k
    rw [hb] at hfx
    simp only [Bool.false_eq_true, if_false] at hfx
    rw [hfx]

theorem ma_xorInto_unfold (F : Nat) (c : Ctx) (X K V : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "xorInto" [X, K, V])
      = SExpr.evalF maDefs F
          { c with vars := [("x", SExpr.evalF maDefs F c X),
                            ("k", SExpr.evalF maDefs F c K),
                            ("v", SExpr.evalF maDefs F c V)] ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (.var "v") (.lit 1)
            (SExpr.app "flip" [.var "x", .var "k"]) (.var "x")) := by
  conv_lhs => rw [SExpr.evalF]
  rw [xorInto_lookup]
  rfl

theorem ma_xorInto_value (F : Nat) (c : Ctx) (X K V : SExpr) (x k v : Nat)
    (hx : SExpr.evalF maDefs (F+2) c X = (x : ℂ))
    (hk : SExpr.evalF maDefs (F+2) c K = (k : ℂ))
    (hv : SExpr.evalF maDefs (F+2) c V = (v : ℂ)) :
    SExpr.evalF maDefs (F+3) c (SExpr.app "xorInto" [X, K, V])
      = ((if v = 1 then x ^^^ 2 ^ k else x : Nat) : ℂ) := by
  rw [ma_xorInto_unfold (F+2) c X K V, hx, hk, hv]
  set c' : Ctx := { c with vars := [("x", (x:ℂ)), ("k", (k:ℂ)), ("v", (v:ℂ))] ++ c.vars } with hc'
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvk : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "k") = (k : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvv : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "v") = (v : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  refine valN_iteCmp_eq maDefs (F+2) c' _ _ _ _ v 1
    (if v = 1 then x ^^^ 2 ^ k else x) (hvv (F+2)) (valN_lit _ _ _ _) ?_ ?_
  · intro hcond
    rw [if_pos hcond]
    exact ma_flip_value F c' (.var "x") (.var "k") x k (hvx (F+1)) (hvk (F+1))
  · intro hcond
    rw [if_neg hcond]
    exact hvx (F+2)

theorem ma_cxV_unfold (F : Nat) (c : Ctx) (U W X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "cxV" [U, W, X])
      = SExpr.evalF maDefs F
          { c with vars := [("u", SExpr.evalF maDefs F c U),
                            ("w", SExpr.evalF maDefs F c W),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          (SExpr.app "xorInto"
            [.var "x", .var "w", SExpr.app "bit" [.var "x", .var "u"]]) := by
  conv_lhs => rw [SExpr.evalF]
  rw [cxV_lookup]
  rfl

theorem ma_cxV_value (F : Nat) (c : Ctx) (U W X : SExpr) (u w x : Nat)
    (hu : SExpr.evalF maDefs (F+3) c U = (u : ℂ))
    (hw : SExpr.evalF maDefs (F+3) c W = (w : ℂ))
    (hx : SExpr.evalF maDefs (F+3) c X = (x : ℂ)) :
    SExpr.evalF maDefs (F+4) c (SExpr.app "cxV" [U, W, X]) = ((cxNat u w x : Nat) : ℂ) := by
  rw [ma_cxV_unfold (F+3) c U W X, hu, hw, hx]
  set c' : Ctx := { c with vars := [("u", (u:ℂ)), ("w", (w:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvu : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "u") = (u : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvw : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "w") = (w : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  rw [ma_xorInto_value F c' (.var "x") (.var "w") (SExpr.app "bit" [.var "x", .var "u"])
        x w (if Nat.testBit x u then 1 else 0) (hvx (F+2)) (hvw (F+2))
        (ma_bit_value (F+1) c' (.var "x") (.var "u") x u (hvx (F+1)) (hvu (F+1)))]
  unfold cxNat
  cases h : Nat.testBit x u <;> simp [h]

theorem ma_ccxV_unfold (F : Nat) (c : Ctx) (U V W X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "ccxV" [U, V, W, X])
      = SExpr.evalF maDefs F
          { c with vars := [("u", SExpr.evalF maDefs F c U),
                            ("v", SExpr.evalF maDefs F c V),
                            ("w", SExpr.evalF maDefs F c W),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          (SExpr.app "xorInto"
            [.var "x", .var "w",
             SExpr.mul (SExpr.app "bit" [.var "x", .var "u"])
                       (SExpr.app "bit" [.var "x", .var "v"])]) := by
  conv_lhs => rw [SExpr.evalF]
  rw [ccxV_lookup]
  rfl

theorem ma_ccxV_value (F : Nat) (c : Ctx) (U V W X : SExpr) (u v w x : Nat)
    (hu : SExpr.evalF maDefs (F+3) c U = (u : ℂ))
    (hv : SExpr.evalF maDefs (F+3) c V = (v : ℂ))
    (hw : SExpr.evalF maDefs (F+3) c W = (w : ℂ))
    (hx : SExpr.evalF maDefs (F+3) c X = (x : ℂ)) :
    SExpr.evalF maDefs (F+4) c (SExpr.app "ccxV" [U, V, W, X])
      = ((ccxNat u v w x : Nat) : ℂ) := by
  rw [ma_ccxV_unfold (F+3) c U V W X, hu, hv, hw, hx]
  set c' : Ctx := { c with vars := [("u", (u:ℂ)), ("v", (v:ℂ)), ("w", (w:ℂ)),
                                    ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvu : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "u") = (u : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvv : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "v") = (v : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvw : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "w") = (w : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hmul : SExpr.evalF maDefs (F+2) c'
      (SExpr.mul (SExpr.app "bit" [.var "x", .var "u"])
                 (SExpr.app "bit" [.var "x", .var "v"]))
      = (((if Nat.testBit x u then 1 else 0) * (if Nat.testBit x v then 1 else 0) : Nat) : ℂ) :=
    valN_mul maDefs (F+2) c' _ _ _ _
      (ma_bit_value (F+1) c' (.var "x") (.var "u") x u (hvx (F+1)) (hvu (F+1)))
      (ma_bit_value (F+1) c' (.var "x") (.var "v") x v (hvx (F+1)) (hvv (F+1)))
  rw [ma_xorInto_value F c' (.var "x") (.var "w") _
        x w ((if Nat.testBit x u then 1 else 0) * (if Nat.testBit x v then 1 else 0))
        (hvx (F+2)) (hvw (F+2)) hmul]
  unfold ccxNat
  cases hbu : Nat.testBit x u <;> cases hbv : Nat.testBit x v <;> simp [hbu, hbv]

theorem ma_vFirst_unfold (F : Nat) (c : Ctx) (X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vFirst" [X])
      = SExpr.evalF maDefs F
          { c with vars := [("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          (SExpr.app "cxV" [.lit 2, .lit 4,
            SExpr.app "cxV" [.lit 2, .lit 3,
              SExpr.app "ccxV" [.lit 0, .lit 1, .lit 2, .var "x"]]]) := by
  conv_lhs => rw [SExpr.evalF]
  rw [vFirst_lookup]
  rfl

/-- ★★★★★ **`vFirst` IS THE BODY OF `gidneyFirst`, AS ARITHMETIC.**  Seven `.app` levels deep, so
    `F+7`; each nested call is one §8 chain. -/
theorem ma_vFirst_value (F : Nat) (c : Ctx) (X : SExpr) (x : Nat)
    (hx : SExpr.evalF maDefs (F+6) c X = (x : ℂ)) :
    SExpr.evalF maDefs (F+7) c (SExpr.app "vFirst" [X])
      = ((cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 x)) : Nat) : ℂ) := by
  rw [ma_vFirst_unfold (F+6) c X, hx]
  set c' : Ctx := { c with vars := [("x", (x:ℂ))] ++ c.vars } with hc'
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hccx := ma_ccxV_value F c' (.lit 0) (.lit 1) (.lit 2) (.var "x") 0 1 2 x
    (valN_lit _ _ _ _) (valN_lit _ _ _ _) (valN_lit _ _ _ _) (hvx (F+3))
  have hmid := ma_cxV_value (F+1) c' (.lit 2) (.lit 3) _ 2 3 (ccxNat 0 1 2 x)
    (valN_lit _ _ _ _) (valN_lit _ _ _ _) hccx
  exact ma_cxV_value (F+2) c' (.lit 2) (.lit 4) _ 2 4 (cxNat 2 3 (ccxNat 0 1 2 x))
    (valN_lit _ _ _ _) (valN_lit _ _ _ _) hmid



/-! ## §6 ★★★★★★ `gidneyFirst` — THE ROW -/



theorem gidneyFirst_binders : maGidneyFirstReq.binders
    = [("x", some (SExpr.pow (.lit 2) (.lit 5)))] := rfl

theorem gidneyFirst_assumes : maGidneyFirstReq.assumes
    = some { ket := .w (.ketE (.var "x") (.range .q (.lit 0) (.lit 5))) } := rfl

theorem gidneyFirst_ensures : maGidneyFirstReq.ensures
    = some { ket := .w (.ketE (.app "vFirst" [.var "x"]) (.range .q (.lit 0) (.lit 5))) } := rfl

theorem gidneyFirst_lower (dim off : Nat) (env : VarEnv) :
    (FormalRV.QParam.elabAt maGadgets [] 8 env
        (Circ.call "gidneyFirst" [] MapExpr.idM)).toBaseCom [] dim env off
      = some (Com.useq (Com.embedU (BaseUCom.CCX (off+0) (off+1) (off+2)))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+3)))
                          (Com.embedU (BaseUCom.CNOT (off+2) (off+4))))) := rfl

theorem gidneyFirst_wires (de : DefEnv) (F : Nat) (c : Ctx) :
    Band.wires de F c (Band.range Space.q (SExpr.lit 0) (SExpr.lit 5)) = [0,1,2,3,4] := by
  have h0 : toN (SExpr.evalF de F c (SExpr.lit 0)) = 0 := by simp [SExpr.evalF, toN, toI]
  have h5 : toN (SExpr.evalF de F c (SExpr.lit 5)) = 5 := by simp [SExpr.evalF, toN, toI]
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires, h0, h5, hsp, Bool.false_eq_true, if_false]
  decide

/-! ### the five-wire band write, read back -/

theorem wb5_0 (v : Nat) : writeBits [0,1,2,3,4] v (fun _ => false) 0 = Nat.testBit v 0 := by
  simp [writeBits, List.zipIdx, setAt]
theorem wb5_1 (v : Nat) : writeBits [0,1,2,3,4] v (fun _ => false) 1 = Nat.testBit v 1 := by
  simp [writeBits, List.zipIdx, setAt]
theorem wb5_2 (v : Nat) : writeBits [0,1,2,3,4] v (fun _ => false) 2 = Nat.testBit v 2 := by
  simp [writeBits, List.zipIdx, setAt]
theorem wb5_3 (v : Nat) : writeBits [0,1,2,3,4] v (fun _ => false) 3 = Nat.testBit v 3 := by
  simp [writeBits, List.zipIdx, setAt]
theorem wb5_4 (v : Nat) : writeBits [0,1,2,3,4] v (fun _ => false) 4 = Nat.testBit v 4 := by
  simp [writeBits, List.zipIdx, setAt]

theorem wb5_hi (v k : Nat) (hk : 5 ≤ k) :
    writeBits [0,1,2,3,4] v (fun _ => false) k = false := by
  have e0 : ¬ (k = 0) := by omega
  have e1 : ¬ (k = 1) := by omega
  have e2 : ¬ (k = 2) := by omega
  have e3 : ¬ (k = 3) := by omega
  have e4 : ¬ (k = 4) := by omega
  simp [writeBits, List.zipIdx, setAt, e0, e1, e2, e3, e4]

/-! ### THE ROW -/

set_option maxHeartbeats 4000000 in
theorem gidneyFirst_correct (F : Nat) (c : Ctx) (dim : Nat) (hdim : 5 ≤ dim) :
    specTriple maGidneyFirstReq maDefs (F+7) c dim
      (Com.useq (Com.embedU (BaseUCom.CCX 0 1 2))
        (Com.useq (Com.embedU (BaseUCom.CNOT 2 3))
                  (Com.embedU (BaseUCom.CNOT 2 4)))) := by
  have d0 : (0:Nat) < dim := by omega
  have d1 : (1:Nat) < dim := by omega
  have d2 : (2:Nat) < dim := by omega
  have d3 : (3:Nat) < dim := by omega
  have d4 : (4:Nat) < dim := by omega
  refine specTriple_of_basis_relabel maGidneyFirstReq maDefs (F+7) c dim _ _ _
    (fun c' => writeBits [0,1,2,3,4]
        (toN (SExpr.evalF maDefs (F+7) c' (SExpr.app "vFirst" [SExpr.var "x"]))) (fun _ => false))
    gidneyFirst_assumes gidneyFirst_ensures rfl rfl ?_
  rw [gidneyFirst_binders]
  intro j _hj
  set cc := c.withVar "x" ((j : Nat) : ℂ) with hcc
  have hlx : cc.lookupVar "x" = ((j : Nat) : ℂ) := by rw [hcc]; rfl
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((j : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  -- the ensures VALUE, through the `define` chain
  have hV : toN (SExpr.evalF maDefs (F+7) cc (SExpr.app "vFirst" [SExpr.var "x"]))
      = cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 j)) :=
    valN_toN (ma_vFirst_value F cc (SExpr.var "x") j (hvx (F+6)))
  set V := cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 j)) with hVdef
  have hwir := gidneyFirst_wires maDefs (F+7) cc
  refine ⟨?_, ?_⟩
  · -- the ensures CELLS agree with `act`
    intro p hp
    simp only [writerCells, hwir, hV, List.zipIdx, List.map, List.mem_cons,
               List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨d0, by simp only [hV]; simpa using wb5_0 V⟩
    · exact ⟨d1, by simp only [hV]; simpa using wb5_1 V⟩
    · exact ⟨d2, by simp only [hV]; simpa using wb5_2 V⟩
    · exact ⟨d3, by simp only [hV]; simpa using wb5_3 V⟩
    · exact ⟨d4, by simp only [hV]; simpa using wb5_4 V⟩
  · -- the CHANNEL relabels
    have hin : basisOf maDefs (F+7) cc
        (Writer.ketE (SExpr.var "x") (Band.range Space.q (SExpr.lit 0) (SExpr.lit 5)))
        (fun _ => false) = writeBits [0,1,2,3,4] j (fun _ => false) := by
      simp only [basisOf, hwir, valN_toN (hvx (F+7))]
    rw [hin]
    simp only [hV]
    set g := writeBits [0,1,2,3,4] j (fun _ => false) with hg
    have g0 : g 0 = Nat.testBit j 0 := wb5_0 j
    have g1 : g 1 = Nat.testBit j 1 := wb5_1 j
    have g2 : g 2 = Nat.testBit j 2 := wb5_2 j
    have g3 : g 3 = Nat.testBit j 3 := wb5_3 j
    have g4 : g 4 = Nat.testBit j 4 := wb5_4 j
    show c_eval (Com.embedU (BaseUCom.CNOT 2 4))
           (c_eval (Com.embedU (BaseUCom.CNOT 2 3))
             (c_eval (Com.embedU (BaseUCom.CCX 0 1 2))
               (f_to_vec dim g * (f_to_vec dim g)ᴴ))) = _
    rw [c_eval_ccx_basis dim 0 1 2 d0 d1 d2 (by omega) (by omega) (by omega) g]
    set f1 := update g 2 (xor (g 2) (g 0 && g 1)) with hf1
    rw [c_eval_cx_basis dim 2 3 d2 d3 (by omega) f1]
    set f2 := update f1 3 (xor (f1 3) (f1 2)) with hf2
    rw [c_eval_cx_basis dim 2 4 d2 d4 (by omega) f2]
    have hfin : update f2 4 (xor (f2 4) (f2 2)) = writeBits [0,1,2,3,4] V (fun _ => false) := by
      funext k
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk
      · rw [wb5_0 V, hVdef, vFirst_bit0]
        simp only [hf2, hf1, update]
        simp [g0]
      · rw [wb5_1 V, hVdef, vFirst_bit1]
        simp only [hf2, hf1, update]
        simp [g1]
      · rw [wb5_2 V, hVdef, vFirst_bit2]
        simp only [hf2, hf1, update]
        simp [g0, g1, g2]
      · rw [wb5_3 V, hVdef, vFirst_bit3]
        simp only [hf2, hf1, update]
        simp [g0, g1, g2, g3]
      · rw [wb5_4 V, hVdef, vFirst_bit4]
        simp only [hf2, hf1, update]
        simp [g0, g1, g2, g4]
      · rw [wb5_hi V k hk]
        have n0 : ¬ (k = 2) := by omega
        have n3 : ¬ (k = 3) := by omega
        have n4 : ¬ (k = 4) := by omega
        simp only [hf2, hf1, update]
        simp [n0, n3, n4, hg, wb5_hi j k hk]
    rw [hfin]
    rfl

/-- ★★★★★★ **THE TWO HALVES MEET** — the circuit is not named here; it is whatever the CORPUS
    lowers to, and the spec is whatever the CORPUS parses. -/
theorem gidneyFirst_meets_its_spec (F : Nat) (c : Ctx) (dim : Nat) (hdim : 5 ≤ dim)
    (env : VarEnv) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 env
            (Circ.call "gidneyFirst" [] MapExpr.idM)).toBaseCom [] dim env 0 = some C) :
    specTriple maGidneyFirstReq maDefs (F+7) c dim C := by
  rw [gidneyFirst_lower] at hC
  cases hC
  exact gidneyFirst_correct F c dim hdim


/-! ## §7 the `gidneyInterior` pins — the parsed shapes and the PARAMETRIC lowering -/

theorem gidneyInterior_binders : maGidneyInteriorReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5))))] := rfl

theorem gidneyInterior_assumes : maGidneyInteriorReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)))) } := rfl

theorem gidneyInterior_ensures : maGidneyInteriorReq.ensures
    = some { ket := .w (.ketE (.app "vInt" [.var "i", .var "x"])
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)))) } := rfl

theorem gidneyInterior_lower (dim off I : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("i", I)]
        (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)).toBaseCom
          [] dim [("i", I)] off
      = some (Com.useq (Com.embedU (BaseUCom.CCX (off+3*I) (off+(3*I+1)) (off+(3*I+2))))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*(I-1)+2)) (off+(3*I+2))))
                  (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)))))
                            (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)+1))))))) := rfl


/-! ## §7 ★★★★★ `gidneyInterior` — THE FIRST PARAMETRIC ROW

⚠ `gidneyFirst` could enumerate its five wires; this one cannot.  Its band is `q[0, 3*i+5)` and its
six wires are `3*(i-1)+2 … 3*i+4`, so it runs entirely on `CorpusRail` §9 (`basisOf_range_eval`)
and the distinctness side conditions become `omega` obligations under `1 ≤ i`.

⚠ `3*(i-1)+2` is MONUS at `i = 0` — it would read wire `2`, aliasing the first cell — which is
exactly what the block's `requires 1 ≤ i` rules out.  `hI1` below is that `requires`, and
`valN_sub` cannot even be applied without it. -/

/-- the Nat reading of the file's `vInt` — pinned to the parse by `ma_vInt_value`. -/
def vIntNat (I x : Nat) : Nat :=
  cxNat (3*I+2) (3*(I+1)+1)
    (cxNat (3*I+2) (3*(I+1))
      (cxNat (3*(I-1)+2) (3*I+2)
        (ccxNat (3*I) (3*I+1) (3*I+2) x)))

/-- the file's `vInt` body, named so the `rfl` pin below is a one-liner. -/
abbrev vIntBody : SExpr :=
  SExpr.app "cxV"
    [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
     SExpr.add (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) (.lit 1),
     SExpr.app "cxV"
       [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
        SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1)),
        SExpr.app "cxV"
          [SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2),
           SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
           SExpr.app "ccxV"
             [SExpr.mul (.lit 3) (.var "i"),
              SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 1),
              SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
              .var "x"]]]]

theorem vInt_lookup : maDefs.find? (fun p => p.1 == "vInt")
    = some ("vInt", { params := ["i","x"], body := vIntBody }) := rfl

theorem ma_vInt_unfold (F : Nat) (c : Ctx) (I X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vInt" [I, X])
      = SExpr.evalF maDefs F
          { c with vars := [("i", SExpr.evalF maDefs F c I),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vIntBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vInt_lookup]
  rfl

/-- ★★★★★ `vInt` IS the body of `gidneyInterior`, as arithmetic.  Eight `.app` levels deep. -/
theorem ma_vInt_value (F : Nat) (c : Ctx) (Ie Xe : SExpr) (I x : Nat)
    (hI : SExpr.evalF maDefs (F+7) c Ie = (I : ℂ))
    (hx : SExpr.evalF maDefs (F+7) c Xe = (x : ℂ))
    (hI1 : 1 ≤ I) :
    SExpr.evalF maDefs (F+8) c (SExpr.app "vInt" [Ie, Xe]) = ((vIntNat I x : Nat) : ℂ) := by
  rw [ma_vInt_unfold (F+7) c Ie Xe, hI, hx]
  set c' : Ctx := { c with vars := [("i", (I:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvi : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  -- the six wire expressions, as naturals
  have e3i : ∀ f, SExpr.evalF maDefs f c' (SExpr.mul (.lit 3) (.var "i")) = ((3*I : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 3 I (valN_lit _ _ _ _) (hvi f)
  have eA : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2)) = ((3*I+2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*I) 2 (e3i f) (valN_lit _ _ _ _)
  have eQ : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 1)) = ((3*I+1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*I) 1 (e3i f) (valN_lit _ _ _ _)
  have ei1 : ∀ f, SExpr.evalF maDefs f c' (SExpr.add (.var "i") (.lit 1)) = ((I+1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ I 1 (hvi f) (valN_lit _ _ _ _)
  have eB' : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) = ((3*(I+1) : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 3 (I+1) (valN_lit _ _ _ _) (ei1 f)
  have eB : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) (.lit 1))
      = ((3*(I+1)+1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*(I+1)) 1 (eB' f) (valN_lit _ _ _ _)
  have ei_1 : ∀ f, SExpr.evalF maDefs f c' (SExpr.sub (.var "i") (.lit 1)) = ((I-1 : Nat) : ℂ) :=
    fun f => valN_sub _ _ _ _ _ I 1 (hvi f) (valN_lit _ _ _ _) hI1
  have eC : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2))
      = ((3*(I-1)+2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*(I-1)) 2
      (valN_mul _ _ _ _ _ 3 (I-1) (valN_lit _ _ _ _) (ei_1 f)) (valN_lit _ _ _ _)
  -- innermost first
  have h1 := ma_ccxV_value F c' _ _ _ _ (3*I) (3*I+1) (3*I+2) x
    (e3i (F+3)) (eQ (F+3)) (eA (F+3)) (hvx (F+3))
  have h2 := ma_cxV_value (F+1) c' _ _ _ (3*(I-1)+2) (3*I+2) (ccxNat (3*I) (3*I+1) (3*I+2) x)
    (eC (F+4)) (eA (F+4)) h1
  have h3 := ma_cxV_value (F+2) c' _ _ _ (3*I+2) (3*(I+1))
    (cxNat (3*(I-1)+2) (3*I+2) (ccxNat (3*I) (3*I+1) (3*I+2) x))
    (eA (F+5)) (eB' (F+5)) h2
  exact ma_cxV_value (F+3) c' _ _ _ (3*I+2) (3*(I+1)+1) _ (eA (F+6)) (eB (F+6)) h3

/-! ### §7b the four cells of `vInt`, BIT BY BIT -/

theorem vIntNat_bit_A (I x : Nat) (hI : 1 ≤ I) :
    Nat.testBit (vIntNat I x) (3*I+2)
      = xor (xor (Nat.testBit x (3*I+2)) (Nat.testBit x (3*I) && Nat.testBit x (3*I+1)))
            (Nat.testBit x (3*(I-1)+2)) := by
  have e1 : ¬ (3*(I+1)+1 = 3*I+2) := by omega
  have e2 : ¬ (3*(I+1) = 3*I+2) := by omega
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vIntNat, testBit_cxNat, testBit_ccxNat, decide_eq_false e1, decide_eq_false e2,
             decide_eq_false eC, decide_true, Bool.and_false, Bool.xor_false, Bool.and_true]

theorem vIntNat_bit_B' (I x : Nat) (hI : 1 ≤ I) :
    Nat.testBit (vIntNat I x) (3*(I+1))
      = xor (Nat.testBit x (3*(I+1)))
            (xor (xor (Nat.testBit x (3*I+2)) (Nat.testBit x (3*I) && Nat.testBit x (3*I+1)))
                 (Nat.testBit x (3*(I-1)+2))) := by
  have e1 : ¬ (3*(I+1)+1 = 3*(I+1)) := by omega
  have e2 : ¬ (3*I+2 = 3*(I+1)) := by omega
  have e3 : ¬ (3*(I+1)+1 = 3*I+2) := by omega
  have e4 : ¬ (3*(I+1) = 3*I+2) := by omega
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vIntNat, testBit_cxNat, testBit_ccxNat, decide_eq_false e1, decide_eq_false e2,
             decide_eq_false e3, decide_eq_false e4, decide_eq_false eC, decide_true,
             Bool.and_false, Bool.xor_false, Bool.and_true]

theorem vIntNat_bit_B (I x : Nat) (hI : 1 ≤ I) :
    Nat.testBit (vIntNat I x) (3*(I+1)+1)
      = xor (Nat.testBit x (3*(I+1)+1))
            (xor (xor (Nat.testBit x (3*I+2)) (Nat.testBit x (3*I) && Nat.testBit x (3*I+1)))
                 (Nat.testBit x (3*(I-1)+2))) := by
  have e2 : ¬ (3*(I+1) = 3*(I+1)+1) := by omega
  have e3 : ¬ (3*I+2 = 3*(I+1)+1) := by omega
  have e4 : ¬ (3*(I+1)+1 = 3*I+2) := by omega
  have e5 : ¬ (3*(I+1) = 3*I+2) := by omega
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vIntNat, testBit_cxNat, testBit_ccxNat, decide_eq_false e2, decide_eq_false e3,
             decide_eq_false e4, decide_eq_false e5, decide_eq_false eC, decide_true,
             Bool.and_false, Bool.xor_false, Bool.and_true]

theorem vIntNat_bit_other (I x k : Nat) (hI : 1 ≤ I)
    (h1 : k ≠ 3*I+2) (h2 : k ≠ 3*(I+1)) (h3 : k ≠ 3*(I+1)+1) :
    Nat.testBit (vIntNat I x) k = Nat.testBit x k := by
  have e1 : ¬ (3*(I+1)+1 = k) := by omega
  have e2 : ¬ (3*(I+1) = k) := by omega
  have e3 : ¬ (3*I+2 = k) := by omega
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vIntNat, testBit_cxNat, testBit_ccxNat, decide_eq_false e1, decide_eq_false e2,
             decide_eq_false e3, decide_eq_false eC, Bool.and_false, Bool.xor_false]

/-! ### THE ROW -/

set_option maxHeartbeats 4000000 in
theorem gidneyInterior_correct (F : Nat) (c : Ctx) (dim I : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I) (hdim : 3*I+5 ≤ dim) :
    specTriple maGidneyInteriorReq maDefs (F+8) c dim
      (Com.useq (Com.embedU (BaseUCom.CCX (3*I) (3*I+1) (3*I+2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
          (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
                    (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))))) := by
  refine specTriple_of_basis_relabel maGidneyInteriorReq maDefs (F+8) c dim _ _ _
    (fun c' => writeBits (List.range (3*I+5))
        (toN (SExpr.evalF maDefs (F+8) c' (SExpr.app "vInt" [SExpr.var "i", SExpr.var "x"])))
        (fun _ => false))
    gidneyInterior_assumes gidneyInterior_ensures rfl rfl ?_
  rw [gidneyInterior_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  -- `i` is a GADGET PARAMETER, not a spec binder: it survives the `withVar "x"` untouched.
  have hli : cc.lookupVar "i" = (I : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hIc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvi : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ hli
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hN : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)) = ((3*I+5 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*I) 5
      (valN_mul _ _ _ _ _ 3 I (valN_lit _ _ _ _) (hvi f)) (valN_lit _ _ _ _)
  have hV : toN (SExpr.evalF maDefs (F+8) cc (SExpr.app "vInt" [SExpr.var "i", SExpr.var "x"]))
      = vIntNat I jx :=
    valN_toN (ma_vInt_value F cc (SExpr.var "i") (SExpr.var "x") I jx
                (hvi (F+7)) (hvx (F+7)) hI1)
  refine ⟨?_, ?_⟩
  · -- the ensures CELLS agree with `act` — by MEMBERSHIP, there is no finite case list
    intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F+8) cc _ _ (3*I+5) (vIntNat I jx)
      (hN (F+8))
      (ma_vInt_value F cc (SExpr.var "i") (SExpr.var "x") I jx (hvi (F+7)) (hvx (F+7)) hI1)
      p hp
    refine ⟨by omega, ?_⟩
    simp only [hV, writeBits_range, if_pos hlt]
    exact hval.symm
  · -- the CHANNEL relabels
    have hin : basisOf maDefs (F+8) cc
        (Writer.ketE (SExpr.var "x")
          (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5))))
        (fun _ => false) = writeBits (List.range (3*I+5)) jx (fun _ => false) := by
      simp only [basisOf, wires_range_zero maDefs (F+8) cc _ (3*I+5) (hN (F+8)),
                 valN_toN (hvx (F+8))]
    rw [hin]
    simp only [hV]
    set g := writeBits (List.range (3*I+5)) jx (fun _ => false) with hg
    have hgv : ∀ w, w < 3*I+5 → g w = Nat.testBit jx w := by
      intro w hw; rw [hg, writeBits_range, if_pos hw]
    have gP : g (3*I)   = Nat.testBit jx (3*I)   := hgv _ (by omega)
    have gQ : g (3*I+1) = Nat.testBit jx (3*I+1) := hgv _ (by omega)
    have gA : g (3*I+2) = Nat.testBit jx (3*I+2) := hgv _ (by omega)
    have gC : g (3*(I-1)+2) = Nat.testBit jx (3*(I-1)+2) := hgv _ (by omega)
    have gB' : g (3*(I+1))   = Nat.testBit jx (3*(I+1))   := hgv _ (by omega)
    have gB : g (3*(I+1)+1) = Nat.testBit jx (3*(I+1)+1) := hgv _ (by omega)
    show c_eval (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
           (c_eval (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
             (c_eval (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
               (c_eval (Com.embedU (BaseUCom.CCX (3*I) (3*I+1) (3*I+2)))
                 (f_to_vec dim g * (f_to_vec dim g)ᴴ)))) = _
    rw [c_eval_ccx_basis dim (3*I) (3*I+1) (3*I+2) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) g]
    set f1 := update g (3*I+2) (xor (g (3*I+2)) (g (3*I) && g (3*I+1))) with hf1
    rw [c_eval_cx_basis dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) f1]
    set f2 := update f1 (3*I+2) (xor (f1 (3*I+2)) (f1 (3*(I-1)+2))) with hf2
    rw [c_eval_cx_basis dim (3*I+2) (3*(I+1)) (by omega) (by omega) (by omega) f2]
    set f3 := update f2 (3*(I+1)) (xor (f2 (3*(I+1))) (f2 (3*I+2))) with hf3
    rw [c_eval_cx_basis dim (3*I+2) (3*(I+1)+1) (by omega) (by omega) (by omega) f3]
    -- the evolved value of the ancilla wire, which every later cell reads
    have nAB' : ¬ ((3*I+2 : Nat) = 3*(I+1)) := by omega
    have nAB  : ¬ ((3*I+2 : Nat) = 3*(I+1)+1) := by omega
    have nB'B : ¬ ((3*(I+1) : Nat) = 3*(I+1)+1) := by omega
    have nCA  : ¬ ((3*(I-1)+2 : Nat) = 3*I+2) := by omega
    -- the ancilla wire after the two writes into it; every later cell READS this
    have hf1A : f1 (3*I+2) = xor (Nat.testBit jx (3*I+2))
        (Nat.testBit jx (3*I) && Nat.testBit jx (3*I+1)) := by
      simp only [hf1, update, eq_self_iff_true, if_true, gA, gP, gQ]
    have hf2A : f2 (3*I+2)
        = xor (xor (Nat.testBit jx (3*I+2)) (Nat.testBit jx (3*I) && Nat.testBit jx (3*I+1)))
              (Nat.testBit jx (3*(I-1)+2)) := by
      simp only [hf2, update, eq_self_iff_true, if_true]
      rw [hf1A]
      congr 1
      simp only [hf1, update]
      rw [if_neg nCA]
      exact gC
    have hf3A : f3 (3*I+2) = f2 (3*I+2) := by
      simp only [hf3, update]; rw [if_neg nAB']
    -- a wire OTHER than the three the gadget writes is carried through untouched
    have hother : ∀ k, ¬ (k = 3*I+2) → ¬ (k = 3*(I+1)) → f3 k = g k := by
      intro k h1 h2
      simp only [hf3, update]; rw [if_neg h2]
      simp only [hf2, update]; rw [if_neg h1]
      simp only [hf1, update]; rw [if_neg h1]
    have hfin : update f3 (3*(I+1)+1) (xor (f3 (3*(I+1)+1)) (f3 (3*I+2)))
        = writeBits (List.range (3*I+5)) (vIntNat I jx) (fun _ => false) := by
      funext k
      rw [writeBits_range]
      by_cases kB : k = 3*(I+1)+1
      · subst kB
        rw [if_pos (by omega), vIntNat_bit_B I jx hI1, ← hf2A, ← hf3A]
        simp only [update, eq_self_iff_true, if_true]
        rw [hother _ (by omega) (by omega), gB]
      · simp only [update, if_neg kB]
        by_cases kB' : k = 3*(I+1)
        · subst kB'
          rw [if_pos (by omega), vIntNat_bit_B' I jx hI1, ← hf2A]
          simp only [hf3, update, eq_self_iff_true, if_true]
          simp only [hf2, update]
          rw [if_neg (by omega : ¬ ((3*(I+1) : Nat) = 3*I+2))]
          simp only [hf1, update]
          rw [if_neg (by omega : ¬ ((3*(I+1) : Nat) = 3*I+2))]
          rw [gB']
        · by_cases kA : k = 3*I+2
          · subst kA
            rw [if_pos (by omega), vIntNat_bit_A I jx hI1, ← hf2A, ← hf3A]
          · rw [hother k kA kB']
            by_cases hk : k < 3*I+5
            · rw [if_pos hk, vIntNat_bit_other I jx k hI1 kA kB' kB]
              exact hgv k hk
            · rw [if_neg hk, hg, writeBits_range, if_neg hk]
    rw [hfin]
    rfl

/-- ★★★★★★ **THE TWO HALVES MEET**, parametrically. -/
theorem gidneyInterior_meets_its_spec (F : Nat) (c : Ctx) (dim I : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I) (hdim : 3*I+5 ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("i", I)]
            (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)).toBaseCom
              [] dim [("i", I)] 0 = some C) :
    specTriple maGidneyInteriorReq maDefs (F+8) c dim C := by
  rw [gidneyInterior_lower] at hC
  cases hC
  simpa using gidneyInterior_correct F c dim I hIc hI1 hdim


/-! ## §8 ★★★★★ `gidneyLast` — the row whose body has a COMPILE-TIME BRANCH

⚠ The gadget is `CCX(3*i, 3*i+1, 3*i+2)` followed by `if i ≠ 0: CX(3*(i-1)+2, 3*i+2)`, i.e.
`Circ.ite (GPred.nonzero (GExpr.var "i")) …`.  `GPred.nonzero e` evaluates to `e.eval ≠ 0`, which
does NOT reduce while `i` is a variable — so a bare `rfl` lowering pin is impossible.

★ THE TRICK, and it keeps the pin a `rfl`: the block's `requires 1 ≤ i` means `i` is a SUCCESSOR.
Writing it as `J+1` makes `(J+1) != 0` reduce STRUCTURALLY (succ vs zero), the `ite` resolves during
elaboration, and the whole lowering is `rfl` again.  No `elab_ite_true` rewriting is needed.
⚠ `(J+1)-1` likewise reduces to `J`, so the control wire literalises to `3*J+2`. -/

/-- the Nat reading of the file's `vLast` — pinned to the parse by `ma_vLast_value`. -/
def vLastNat (I x : Nat) : Nat :=
  cxNat (3*(I-1)+2) (3*I+2) (ccxNat (3*I) (3*I+1) (3*I+2) x)

abbrev vLastBody : SExpr :=
  SExpr.app "cxV"
    [SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2),
     SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
     SExpr.app "ccxV"
       [SExpr.mul (.lit 3) (.var "i"),
        SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 1),
        SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
        .var "x"]]

theorem vLast_lookup : maDefs.find? (fun p => p.1 == "vLast")
    = some ("vLast", { params := ["i","x"], body := vLastBody }) := rfl

theorem ma_vLast_unfold (F : Nat) (c : Ctx) (I X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vLast" [I, X])
      = SExpr.evalF maDefs F
          { c with vars := [("i", SExpr.evalF maDefs F c I),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vLastBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vLast_lookup]
  rfl

/-- ★★★★★ `vLast` IS the body of `gidneyLast`, as arithmetic.  Six `.app` levels deep. -/
theorem ma_vLast_value (F : Nat) (c : Ctx) (Ie Xe : SExpr) (I x : Nat)
    (hI : SExpr.evalF maDefs (F+5) c Ie = (I : ℂ))
    (hx : SExpr.evalF maDefs (F+5) c Xe = (x : ℂ))
    (hI1 : 1 ≤ I) :
    SExpr.evalF maDefs (F+6) c (SExpr.app "vLast" [Ie, Xe]) = ((vLastNat I x : Nat) : ℂ) := by
  rw [ma_vLast_unfold (F+5) c Ie Xe, hI, hx]
  set c' : Ctx := { c with vars := [("i", (I:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvi : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have e3i : ∀ f, SExpr.evalF maDefs f c' (SExpr.mul (.lit 3) (.var "i")) = ((3*I : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 3 I (valN_lit _ _ _ _) (hvi f)
  have eA : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2)) = ((3*I+2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*I) 2 (e3i f) (valN_lit _ _ _ _)
  have eQ : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 1)) = ((3*I+1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*I) 1 (e3i f) (valN_lit _ _ _ _)
  have eC : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2))
      = ((3*(I-1)+2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*(I-1)) 2
      (valN_mul _ _ _ _ _ 3 (I-1) (valN_lit _ _ _ _)
        (valN_sub _ _ _ _ _ I 1 (hvi f) (valN_lit _ _ _ _) hI1)) (valN_lit _ _ _ _)
  have h1 := ma_ccxV_value F c' _ _ _ _ (3*I) (3*I+1) (3*I+2) x
    (e3i (F+3)) (eQ (F+3)) (eA (F+3)) (hvx (F+3))
  exact ma_cxV_value (F+1) c' _ _ _ (3*(I-1)+2) (3*I+2) _ (eC (F+4)) (eA (F+4)) h1

/-! ### the ONE cell of `vLast`, bit by bit -/

theorem vLastNat_bit_A (I x : Nat) (hI : 1 ≤ I) :
    Nat.testBit (vLastNat I x) (3*I+2)
      = xor (xor (Nat.testBit x (3*I+2)) (Nat.testBit x (3*I) && Nat.testBit x (3*I+1)))
            (Nat.testBit x (3*(I-1)+2)) := by
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vLastNat, testBit_cxNat, testBit_ccxNat, decide_eq_false eC,
             decide_true, Bool.and_false, Bool.xor_false, Bool.and_true]

theorem vLastNat_bit_other (I x k : Nat) (hI : 1 ≤ I) (h1 : k ≠ 3*I+2) :
    Nat.testBit (vLastNat I x) k = Nat.testBit x k := by
  have e3 : ¬ (3*I+2 = k) := by omega
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vLastNat, testBit_cxNat, testBit_ccxNat, decide_eq_false e3, decide_eq_false eC,
             Bool.and_false, Bool.xor_false]

/-! ### the pins -/

theorem gidneyLast_binders : maGidneyLastReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3))))] := rfl

theorem gidneyLast_assumes : maGidneyLastReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)))) } := rfl

theorem gidneyLast_ensures : maGidneyLastReq.ensures
    = some { ket := .w (.ketE (.app "vLast" [.var "i", .var "x"])
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)))) } := rfl

/-- ★★★ the lowering, WITH THE COMPILE-TIME BRANCH RESOLVED — `rfl`, because `i = J+1`. -/
theorem gidneyLast_lower (dim off J : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("i", J+1)]
        (Circ.call "gidneyLast" [GExpr.var "i"] MapExpr.idM)).toBaseCom
          [] dim [("i", J+1)] off
      = some (Com.useq
                (Com.embedU (BaseUCom.CCX (off+3*(J+1)) (off+(3*(J+1)+1)) (off+(3*(J+1)+2))))
                (Com.embedU (BaseUCom.CNOT (off+(3*J+2)) (off+(3*(J+1)+2))))) := rfl

/-! ### THE ROW -/

set_option maxHeartbeats 4000000 in
theorem gidneyLast_correct (F : Nat) (c : Ctx) (dim I : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I) (hdim : 3*I+3 ≤ dim) :
    specTriple maGidneyLastReq maDefs (F+6) c dim
      (Com.useq (Com.embedU (BaseUCom.CCX (3*I) (3*I+1) (3*I+2)))
                (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))) := by
  refine specTriple_of_basis_relabel maGidneyLastReq maDefs (F+6) c dim _ _ _
    (fun c' => writeBits (List.range (3*I+3))
        (toN (SExpr.evalF maDefs (F+6) c' (SExpr.app "vLast" [SExpr.var "i", SExpr.var "x"])))
        (fun _ => false))
    gidneyLast_assumes gidneyLast_ensures rfl rfl ?_
  rw [gidneyLast_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  have hli : cc.lookupVar "i" = (I : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hIc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvi : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ hli
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hN : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)) = ((3*I+3 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*I) 3
      (valN_mul _ _ _ _ _ 3 I (valN_lit _ _ _ _) (hvi f)) (valN_lit _ _ _ _)
  have hV : toN (SExpr.evalF maDefs (F+6) cc (SExpr.app "vLast" [SExpr.var "i", SExpr.var "x"]))
      = vLastNat I jx :=
    valN_toN (ma_vLast_value F cc (SExpr.var "i") (SExpr.var "x") I jx
                (hvi (F+5)) (hvx (F+5)) hI1)
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F+6) cc _ _ (3*I+3) (vLastNat I jx)
      (hN (F+6))
      (ma_vLast_value F cc (SExpr.var "i") (SExpr.var "x") I jx (hvi (F+5)) (hvx (F+5)) hI1)
      p hp
    refine ⟨by omega, ?_⟩
    simp only [hV, writeBits_range, if_pos hlt]
    exact hval.symm
  · have hin : basisOf maDefs (F+6) cc
        (Writer.ketE (SExpr.var "x")
          (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3))))
        (fun _ => false) = writeBits (List.range (3*I+3)) jx (fun _ => false) := by
      simp only [basisOf, wires_range_zero maDefs (F+6) cc _ (3*I+3) (hN (F+6)),
                 valN_toN (hvx (F+6))]
    rw [hin]
    simp only [hV]
    set g := writeBits (List.range (3*I+3)) jx (fun _ => false) with hg
    have hgv : ∀ w, w < 3*I+3 → g w = Nat.testBit jx w := by
      intro w hw; rw [hg, writeBits_range, if_pos hw]
    have gP : g (3*I)   = Nat.testBit jx (3*I)   := hgv _ (by omega)
    have gQ : g (3*I+1) = Nat.testBit jx (3*I+1) := hgv _ (by omega)
    have gA : g (3*I+2) = Nat.testBit jx (3*I+2) := hgv _ (by omega)
    have gC : g (3*(I-1)+2) = Nat.testBit jx (3*(I-1)+2) := hgv _ (by omega)
    show c_eval (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
           (c_eval (Com.embedU (BaseUCom.CCX (3*I) (3*I+1) (3*I+2)))
             (f_to_vec dim g * (f_to_vec dim g)ᴴ)) = _
    rw [c_eval_ccx_basis dim (3*I) (3*I+1) (3*I+2) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) g]
    set f1 := update g (3*I+2) (xor (g (3*I+2)) (g (3*I) && g (3*I+1))) with hf1
    rw [c_eval_cx_basis dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) f1]
    have nCA : ¬ ((3*(I-1)+2 : Nat) = 3*I+2) := by omega
    have hfin : update f1 (3*I+2) (xor (f1 (3*I+2)) (f1 (3*(I-1)+2)))
        = writeBits (List.range (3*I+3)) (vLastNat I jx) (fun _ => false) := by
      funext k
      rw [writeBits_range]
      by_cases kA : k = 3*I+2
      · subst kA
        rw [if_pos (by omega), vLastNat_bit_A I jx hI1]
        simp only [update, eq_self_iff_true, if_true]
        simp only [hf1, update, eq_self_iff_true, if_true]
        rw [if_neg nCA, gA, gP, gQ, gC]
      · simp only [update, if_neg kA]
        simp only [hf1, update, if_neg kA]
        by_cases hk : k < 3*I+3
        · rw [if_pos hk, vLastNat_bit_other I jx k hI1 kA]
          exact hgv k hk
        · rw [if_neg hk, hg, writeBits_range, if_neg hk]
    rw [hfin]
    rfl

/-- ★★★★★★ **THE TWO HALVES MEET** — `i` written as `J+1`, which is the block's `requires 1 ≤ i`. -/
theorem gidneyLast_meets_its_spec (F : Nat) (c : Ctx) (dim J : Nat)
    (hIc : c.lookupVar "i" = ((J+1 : Nat) : ℂ)) (hdim : 3*(J+1)+3 ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("i", J+1)]
            (Circ.call "gidneyLast" [GExpr.var "i"] MapExpr.idM)).toBaseCom
              [] dim [("i", J+1)] 0 = some C) :
    specTriple maGidneyLastReq maDefs (F+6) c dim C := by
  rw [gidneyLast_lower] at hC
  cases hC
  simpa using gidneyLast_correct F c dim (J+1) hIc (by omega) hdim


/-! ## §9 ★★★★★★ `finalCxCascade` — THE FIRST `for` ROW **AND** THE FIRST RECURSIVE `define`

Two firsts land together here, because the corpus pairs them: a `for` in the PROGRAM column is
specified by a RECURSIVE `define` in the SPEC column, and neither half was reachable before.

★ THE PROGRAM HALF is `for 0 ≤ i < n: CX(3*i, 3*i+1)` — `elab_forRange` is a `rfl`, so the
elaboration IS `unrollAsc`, and `CorpusRail` §10 turns that into a `Com` fold at a SYMBOLIC trip
count.  Nothing is unrolled at a numeral.

★ THE SPEC HALF is `vCas`, written in the file as TWO source lines:

```
define vCas(0, x)   = x
define vCas(m+1, x) = cxV(3*m, 3*m+1, vCas(m, x))
```

⚠⚠ **THEY PARSE TO ONE ENTRY, NOT TWO.**  `QParamParser.collectDefines` folds a recursive pair into
a single body whose BASE CASE IS THE `iteCmp` GUARD, substituting `m := m-1` through the step body:
`vCas(m,x) = if m = 0 then x else cxV(3*(m-1), 3*(m-1)+1, vCas(m-1, x))`.  A row that expected two
entries would be proving a claim about whichever line won the name lookup.  `vCas_lookup` pins the
FOLDED body, so the assumption is checked and not made.

⚠ **THE FOLD DIRECTIONS AGREE — CHECKED, NOT ASSUMED.**  `(List.range n).foldl` applies `k = 0`
FIRST; `vCasNat (m+1)` applies `cxNat (3*m) (3*m+1)` OUTERMOST, i.e. LAST, at `k = m = n-1`.  Same
order.  (Had they disagreed the row would need `List.reverse`, and `inverse-folds-peel-opposite-ends`
is the memory of that going wrong elsewhere.)

⚠ **THE BAND IS `q[0, 3*n-1)`, WHICH IS MONUS.**  `valN_sub` cannot be applied without `1 ≤ 3*n`,
so the block's `requires 1 ≤ n` is load-bearing here exactly as it is in `gidneyInterior`. -/

/-- the Nat reading of the file's `vCas` — pinned to the parse by `ma_vCas_value`. -/
def vCasNat : Nat → Nat → Nat
  | 0,   x => x
  | m+1, x => cxNat (3*m) (3*m+1) (vCasNat m x)

/-- the file's `vCas` body AFTER the recursive-pair fold.  ⚠ `Lean`'s structure-instance column
    rule breaks a multi-line `_lookup` pin, so the body is named first (as `vIntBody` is). -/
abbrev vCasBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "m") (.lit 0) (.var "x")
    (SExpr.app "cxV"
      [SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1)),
       SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1))) (.lit 1),
       SExpr.app "vCas" [SExpr.sub (.var "m") (.lit 1), .var "x"]])

theorem vCas_lookup : maDefs.find? (fun p => p.1 == "vCas")
    = some ("vCas", { params := ["m","x"], body := vCasBody }) := rfl

theorem ma_vCas_unfold (F : Nat) (c : Ctx) (M X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vCas" [M, X])
      = SExpr.evalF maDefs F
          { c with vars := [("m", SExpr.evalF maDefs F c M),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vCasBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vCas_lookup]
  rfl

/-- ★★★★★★ **A RECURSIVE `define`, AS A VALUE — AND THE FUEL CLOSES EXACTLY.**

⚠⚠ `recursive-defines-are-fuel-bounded`: a `∀ m` claim about a recursive `define` is FALSE past its
fuel, so the fuel is part of the statement.  Entering `vCas` costs 1 and its `cxV` costs 4, giving
`fuel 0 = 1` and `fuel m = fuel (m-1) + 2`; `2*m+5` is the smallest bound that carries, with no
slack anywhere:

| step                          | fuel      |
|-------------------------------|-----------|
| the call                      | `2*m+5`   |
| the folded body (`iteCmp`)    | `2*m+4`   |
| `ma_cxV_value` at `F' = 2*m`  | `2*m+4`   |
| its arguments                 | `2*m+3`   |
| …and `2*m+3 = 2*(m-1)+5`      | **the induction hypothesis, on the nose** |

★ THE LEADING `F` IS SLACK, DELIBERATELY.  Extra fuel changes nothing — every arm above is stated
at an arbitrary base — and without it this could only ever be cited at the TOP of an expression.
`vAll` nests `vCas` four levels down (`vMFirst(vRevSeg(…, vMLast(…, vCas(…))))`), so the composable
form is the one that admits whatever fuel arrives.

★ THE CONTEXT IS GENERALISED TOO, and that is not cosmetic: the recursive call happens in the
callee's context `c'` (which binds `m` and `x`), not in the caller's `c`. -/
theorem ma_vCas_value (x : Nat) :
    ∀ (m F : Nat) (c : Ctx) (Me Xe : SExpr),
      (∀ f, SExpr.evalF maDefs f c Me = (m : ℂ)) →
      (∀ f, SExpr.evalF maDefs f c Xe = (x : ℂ)) →
      SExpr.evalF maDefs (F + (2*m+5)) c (SExpr.app "vCas" [Me, Xe])
        = ((vCasNat m x : Nat) : ℂ) := by
  intro m
  induction m with
  | zero =>
      intro F c Me Xe hM hX
      have hf : F + (2*0+5) = (F+4) + 1 := by omega
      rw [hf, ma_vCas_unfold (F+4) c Me Xe, hM (F+4), hX (F+4)]
      set c' : Ctx := { c with vars := [("m", ((0:Nat):ℂ)), ("x", ((x:Nat):ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq maDefs (F+4) c' _ _ _ _ 0 0 (vCasNat 0 x)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact valN_var _ _ _ _ _ rfl
      · intro hne; exact absurd rfl hne
  | succ M ih =>
      intro F c Me Xe hM hX
      have hf : F + (2*(M+1)+5) = (F + (2*M+6)) + 1 := by omega
      rw [hf, ma_vCas_unfold (F + (2*M+6)) c Me Xe, hM (F + (2*M+6)), hX (F + (2*M+6))]
      set c' : Ctx := { c with vars := [("m", ((M+1:Nat):ℂ)), ("x", ((x:Nat):ℂ))] ++ c.vars }
        with hc'
      have hvm : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "m") = ((M+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      -- ⚠ `m-1` is MONUS, and `valN_sub` needs `1 ≤ m` — which the `else` arm of the guard is.
      have hpred : ∀ f, SExpr.evalF maDefs f c' (SExpr.sub (.var "m") (.lit 1)) = ((M:Nat):ℂ) := by
        intro f
        have h := valN_sub maDefs f c' (.var "m") (.lit 1) (M+1) 1 (hvm f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hu : ∀ f, SExpr.evalF maDefs f c'
          (SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1))) = ((3*M:Nat):ℂ) :=
        fun f => valN_mul _ _ _ _ _ 3 M (valN_lit _ _ _ _) (hpred f)
      have hw : ∀ f, SExpr.evalF maDefs f c'
          (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1))) (.lit 1))
          = ((3*M+1:Nat):ℂ) :=
        fun f => valN_add _ _ _ _ _ (3*M) 1 (hu f) (valN_lit _ _ _ _)
      -- ★ THE RECURSIVE CALL, at the ARGUMENT fuel of the enclosing `cxV` — and it is exactly the
      --   induction hypothesis's, which is what "no slack" means.
      have hrec : SExpr.evalF maDefs ((F + (2*M+2)) + 3) c'
          (SExpr.app "vCas" [SExpr.sub (.var "m") (.lit 1), .var "x"])
          = ((vCasNat M x : Nat) : ℂ) := by
        have e : (F + (2*M+2)) + 3 = F + (2*M+5) := by omega
        rw [e]
        exact ih F c' _ _ hpred hvx
      have hstep : SExpr.evalF maDefs (F + (2*M+6)) c'
          (SExpr.app "cxV"
            [SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1)),
             SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1))) (.lit 1),
             SExpr.app "vCas" [SExpr.sub (.var "m") (.lit 1), .var "x"]])
          = ((cxNat (3*M) (3*M+1) (vCasNat M x) : Nat) : ℂ) := by
        have e : F + (2*M+6) = (F + (2*M+2)) + 4 := by omega
        rw [e]
        exact ma_cxV_value (F + (2*M+2)) c' _ _ _ (3*M) (3*M+1) (vCasNat M x)
          (hu _) (hw _) hrec
      refine valN_iteCmp_eq maDefs (F + (2*M+6)) c' _ _ _ _ (M+1) 0 (vCasNat (M+1) x)
        (hvm _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _; exact hstep

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `ma_vCas_value` has two `∀ fuel` hypotheses and a fuel bound;
    a bound that were never met would make it green and useless.  This one COMPUTES: two trips of
    the cascade carry `3` to `1` (`cxV(0,1,·)` clears bit 1's XOR, `cxV(3,4,·)` is inert), at the
    stated fuel and against the FILE's `maDefs`. -/
theorem ma_vCas_value_is_satisfiable (c : Ctx) :
    SExpr.evalF maDefs 9 c (SExpr.app "vCas" [SExpr.lit 2, SExpr.lit 3]) = ((1 : Nat) : ℂ) := by
  have h := ma_vCas_value 3 2 0 c (SExpr.lit 2) (SExpr.lit 3)
    (fun _ => valN_lit _ _ _ _) (fun _ => valN_lit _ _ _ _)
  have e : vCasNat 2 3 = 1 := by decide
  rw [e] at h
  exact h

/-! ### the pins -/

theorem finalCxCascade_binders : maFinalCxCascadeReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.sub (SExpr.mul (.lit 3) (.var "n")) (.lit 1))))] := rfl

theorem finalCxCascade_assumes : maFinalCxCascadeReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.sub (SExpr.mul (.lit 3) (.var "n")) (.lit 1)))) } := rfl

theorem finalCxCascade_ensures : maFinalCxCascadeReq.ensures
    = some { ket := .w (.ketE (.app "vCas" [.var "n", .var "x"])
        (.range .q (.lit 0) (SExpr.sub (SExpr.mul (.lit 3) (.var "n")) (.lit 1)))) } := rfl

/-- ★★★★★ **THE LOWERING OF A `for`, AT A SYMBOLIC TRIP COUNT.**  `elab_forRange` is a `rfl`, so
    the `show` below is the whole elaboration; §10's `toBaseCom_unrollAsc` does the rest.
    ⚠ The binder is bound to `lo + k`, so the cell's wires arrive as `3*(0+k)` — the `Nat.zero_add`
    is not cosmetic, it is the only step that is not `rfl`. -/
theorem finalCxCascade_lower (dim off N : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("n", N)]
        (Circ.call "finalCxCascade" [GExpr.var "n"] MapExpr.idM)).toBaseCom [] dim [("n", N)] off
      = some ((List.range N).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (off+3*k) (off+(3*k+1)))))
          Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.CX (GExpr.lit (3*(0+k))) (GExpr.lit (3*(0+k)+1))) N).toBaseCom
        [] dim [("n", N)] off = _
  refine toBaseCom_unrollAsc [] dim [("n", N)] off _ _ ?_ N
  intro k
  show some (Com.embedU (BaseUCom.CNOT (off+3*(0+k)) (off+(3*(0+k)+1)))) = _
  rw [Nat.zero_add]

/-! ### the loop's BASIS fold IS `vCasNat` -/

/-- ★★★★★ the arithmetic half of the row: `m` trips of the cell carry the band write of `x` to the
    band write of `vCasNat m x`.
    ⚠ `m ≤ N` is load-bearing.  Trip `k` writes wire `3*k+1`, which is inside `q[0, 3*N-1)` exactly
    while `k < N`; past that the cell would write OUTSIDE the band and the two sides would differ
    on a wire the band pins to `false`. -/
theorem vCas_fold_eq (N jx : Nat) :
    ∀ m, m ≤ N →
      (List.range m).foldl
          (fun g k => update g (3*k+1) (xor (g (3*k+1)) (g (3*k))))
          (writeBits (List.range (3*N-1)) jx (fun _ => false))
        = writeBits (List.range (3*N-1)) (vCasNat m jx) (fun _ => false) := by
  intro m
  induction m with
  | zero => intro _; simp only [List.range_zero, List.foldl_nil, vCasNat]
  | succ M ih =>
      intro hM1
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      funext k
      have b1 : 3*M+1 < 3*N-1 := by omega
      have b2 : 3*M < 3*N-1 := by omega
      by_cases hk : k = 3*M+1
      · subst hk
        simp [update, writeBits_range, b1, b2, vCasNat, testBit_cxNat]
      · have hk' : ¬ (3*M+1 = k) := by omega
        by_cases hlt : k < 3*N-1
        · simp [update, writeBits_range, hk, hk', hlt, vCasNat, testBit_cxNat]
        · simp [update, writeBits_range, hk, hlt, vCasNat]

/-! ### THE ROW -/

/-! ★★★ **THROUGH `CorpusRail` §9d's DRIVER.**  ⚠ This row was 45 lines of binder/band plumbing
plus 12 lines of content; the driver absorbs the plumbing and what is left below IS the content:
the band width (`3*n-1`, where `requires 1 ≤ n` is spent on the MONUS), the `define`'s value, and
the loop's action.  Every remaining contiguous-band row should be written this way. -/

set_option maxHeartbeats 4000000 in
theorem finalCxCascade_correct (F : Nat) (c : Ctx) (dim N : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hN1 : 1 ≤ N) (hdim : 3*N-1 ≤ dim) :
    specTriple maFinalCxCascadeReq maDefs (F + (2*N+5)) c dim
      ((List.range N).foldl
        (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (3*k) (3*k+1)))) Com.cskip) := by
  -- `n` is a GADGET PARAMETER, not a spec binder: it survives the `withVar "x"` untouched.
  have hvn : ∀ (j : Nat) f, SExpr.evalF maDefs f (c.withVar "x" (j:ℂ)) (SExpr.var "n")
      = ((N : Nat) : ℂ) :=
    fun j f => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  refine specTriple_of_range_row _ _ _ _ _ _ "x" _ _ _ (3*N-1) (vCasNat N)
    finalCxCascade_binders finalCxCascade_assumes finalCxCascade_ensures
    -- the band width — ⚠ MONUS, so `requires 1 ≤ n` is what lets `valN_sub` fire
    (fun j => valN_sub _ _ _ _ _ (3*N) 1
      (valN_mul _ _ _ _ _ 3 N (valN_lit _ _ _ _) (hvn j _)) (valN_lit _ _ _ _) (by omega))
    -- the `define`'s value
    (fun j => ma_vCas_value j N F _ _ _ (hvn j)
      (fun f => valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])))
    hdim ?_
  -- the CHANNEL: ⚠ the cell's wires GROW with `k`, so `c_eval_cx_basis`'s `< dim` is available
  -- only under `k ∈ List.range N` — which is exactly why §5's hypothesis is bounded.
  intro j
  have hloop := c_eval_loop_basis (dim := dim)
    (fun k => Com.embedU (BaseUCom.CNOT (3*k) (3*k+1)))
    (fun k g => update g (3*k+1) (xor (g (3*k+1)) (g (3*k))))
    (List.range N)
    (fun k hk g => c_eval_cx_basis dim (3*k) (3*k+1)
      (by have := List.mem_range.mp hk; omega)
      (by have := List.mem_range.mp hk; omega) (by omega) g)
    (writeBits (List.range (3*N-1)) j (fun _ => false))
  exact hloop.trans (congrArg (pureOf dim) (vCas_fold_eq N j N (le_refl N)))

/-- ★★★★★★ **THE TWO HALVES MEET**, over a `for` at a symbolic trip count. -/
theorem finalCxCascade_meets_its_spec (F : Nat) (c : Ctx) (dim N : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hN1 : 1 ≤ N) (hdim : 3*N-1 ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("n", N)]
            (Circ.call "finalCxCascade" [GExpr.var "n"] MapExpr.idM)).toBaseCom
              [] dim [("n", N)] 0 = some C) :
    specTriple maFinalCxCascadeReq maDefs (F + (2*N+5)) c dim C := by
  rw [finalCxCascade_lower] at hC
  cases hC
  simpa using finalCxCascade_correct F c dim N hNc hN1 hdim

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS FOR THE ROW.**  `1 ≤ n`, `3*n-1 ≤ dim` and `hC` could in
    principle be jointly unsatisfiable, and the row would still be green
    (`unsatisfiable-hypothesis-passes-every-gate`).  Here they are all discharged at once, and `hC`
    is supplied by THE CORPUS'S OWN LOWERING rather than assumed — so there is no circuit
    hypothesis left at all. -/
theorem finalCxCascade_row_is_satisfiable (F : Nat) (c : Ctx)
    (hc : c.lookupVar "n" = ((2 : Nat) : ℂ)) :
    specTriple maFinalCxCascadeReq maDefs (F + (2*2+5)) c 5
      ((List.range 2).foldl
        (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (0+3*k) (0+(3*k+1)))))
        Com.cskip) :=
  finalCxCascade_meets_its_spec F c 5 2 hc (by omega) (by omega) _ (finalCxCascade_lower 5 0 2)


/-! ## §10 ★★★★★★ `gidneyForwardProp` — A `for` WHOSE CELL IS A **DIFFERENT GADGET** EACH TRIP

```
gadget gidneyForwardProp[q: 3*m+2](m):
  for 0 ≤ i < m:
    if i ≠ 0: gidneyInterior(i) @ id()
    else:     gidneyFirst()   @ id()
ensures {{ |vFwd(m-1, x)⟩_q[0, 3*m+2) }}
```

★ `finalCxCascade` (§9) had ONE cell shape repeated; this one alternates, and the two branches do
not even have the same gate count (3 vs 4).  The `if` is a COMPILE-TIME branch — `GPred.nonzero`
does not reduce at a variable — but inside `unrollAsc` the trip index is a bound `k`, so a single
`cases k` makes BOTH branches `rfl`.  That is the whole trick, and it is why `fpCell`/`fpAct` are
defined by cases on the trip rather than as one expression.

⚠ `elab_forRange` binds the body at `lo + k`, so the wires arrive as `3*(0+k)`.  `Nat.zero_add` is
the only step of the lowering that is not `rfl`.

★ THE SPEC HALF is `vFwd`, the corpus's second recursive `define`, read exactly as `vCas` was:

```
define vFwd(0, x)   = vFirst(x)
define vFwd(m+1, x) = vInt(m+1, vFwd(m, x))
```

⚠ The trip counts line up ONE OFF: `m` trips of the loop realise `vFwd(m-1, ·)`, because trip `0`
is `vFirst` (which is `vFwd`'s BASE case, not a step).  The block's `ensures` says `vFwd(m-1, x)`
and that is what makes it true; `requires 1 ≤ m` is what makes `m-1` meaningful. -/

/-- the Nat reading of the file's `vFwd` — pinned to the parse by `ma_vFwd_value`. -/
def vFwdNat : Nat → Nat → Nat
  | 0,   x => cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 x))
  | m+1, x => vIntNat (m+1) (vFwdNat m x)

/-- the file's `vFwd` body after the recursive-pair fold.  ⚠ the step's index argument is
    `(m-1)+1`, NOT `m`: the source writes `vInt(m+1, …)` and `collectDefines` substitutes
    `m := m-1` through it. -/
abbrev vFwdBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "m") (.lit 0)
    (SExpr.app "vFirst" [.var "x"])
    (SExpr.app "vInt"
      [SExpr.add (SExpr.sub (.var "m") (.lit 1)) (.lit 1),
       SExpr.app "vFwd" [SExpr.sub (.var "m") (.lit 1), .var "x"]])

theorem vFwd_lookup : maDefs.find? (fun p => p.1 == "vFwd")
    = some ("vFwd", { params := ["m","x"], body := vFwdBody }) := rfl

theorem ma_vFwd_unfold (F : Nat) (c : Ctx) (M X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vFwd" [M, X])
      = SExpr.evalF maDefs F
          { c with vars := [("m", SExpr.evalF maDefs F c M),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vFwdBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vFwd_lookup]
  rfl

/-- ★★★★★★ **THE SECOND RECURSIVE `define`, AS A VALUE.**  The fuel recurrence is `vCas`'s with
    different constants: the base case is a `vFirst` call (7 levels) rather than a variable, and
    the step is a `vInt` call (8 levels), so `fuel 0 = 8` and `fuel m = fuel (m-1) + 2`, i.e.
    `2*m+8`.  Again exact — the step's argument fuel is `2*m+6 = 2*(m-1)+8`, the hypothesis on the
    nose.
    ⚠ `ma_vInt_value`'s `1 ≤ I` is discharged from the `else` arm: `I = (m-1)+1`. -/
theorem ma_vFwd_value (x : Nat) :
    ∀ (m F : Nat) (c : Ctx) (Me Xe : SExpr),
      (∀ f, SExpr.evalF maDefs f c Me = (m : ℂ)) →
      (∀ f, SExpr.evalF maDefs f c Xe = (x : ℂ)) →
      SExpr.evalF maDefs (F + (2*m+8)) c (SExpr.app "vFwd" [Me, Xe])
        = ((vFwdNat m x : Nat) : ℂ) := by
  intro m
  induction m with
  | zero =>
      intro F c Me Xe hM hX
      have hf : F + (2*0+8) = (F+7) + 1 := by omega
      rw [hf, ma_vFwd_unfold (F+7) c Me Xe, hM (F+7), hX (F+7)]
      set c' : Ctx := { c with vars := [("m", ((0:Nat):ℂ)), ("x", ((x:Nat):ℂ))] ++ c.vars } with hc'
      have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      refine valN_iteCmp_eq maDefs (F+7) c' _ _ _ _ 0 0 (vFwdNat 0 x)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact ma_vFirst_value F c' (SExpr.var "x") x (hvx (F+6))
      · intro hne; exact absurd rfl hne
  | succ M ih =>
      intro F c Me Xe hM hX
      have hf : F + (2*(M+1)+8) = (F + (2*M+9)) + 1 := by omega
      rw [hf, ma_vFwd_unfold (F + (2*M+9)) c Me Xe, hM (F + (2*M+9)), hX (F + (2*M+9))]
      set c' : Ctx := { c with vars := [("m", ((M+1:Nat):ℂ)), ("x", ((x:Nat):ℂ))] ++ c.vars }
        with hc'
      have hvm : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "m") = ((M+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF maDefs f c' (SExpr.sub (.var "m") (.lit 1)) = ((M:Nat):ℂ) := by
        intro f
        have h := valN_sub maDefs f c' (.var "m") (.lit 1) (M+1) 1 (hvm f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hidx : ∀ f, SExpr.evalF maDefs f c'
          (SExpr.add (SExpr.sub (.var "m") (.lit 1)) (.lit 1)) = ((M+1:Nat):ℂ) :=
        fun f => valN_add _ _ _ _ _ M 1 (hpred f) (valN_lit _ _ _ _)
      have hrec : SExpr.evalF maDefs ((F + (2*M+1)) + 7) c'
          (SExpr.app "vFwd" [SExpr.sub (.var "m") (.lit 1), .var "x"])
          = ((vFwdNat M x : Nat) : ℂ) := by
        have e : (F + (2*M+1)) + 7 = F + (2*M+8) := by omega
        rw [e]
        exact ih F c' _ _ hpred hvx
      have hstep : SExpr.evalF maDefs (F + (2*M+9)) c'
          (SExpr.app "vInt"
            [SExpr.add (SExpr.sub (.var "m") (.lit 1)) (.lit 1),
             SExpr.app "vFwd" [SExpr.sub (.var "m") (.lit 1), .var "x"]])
          = ((vIntNat (M+1) (vFwdNat M x) : Nat) : ℂ) := by
        have e : F + (2*M+9) = (F + (2*M+1)) + 8 := by omega
        rw [e]
        exact ma_vInt_value (F + (2*M+1)) c' _ _ (M+1) (vFwdNat M x)
          (hidx _) hrec (by omega)
      refine valN_iteCmp_eq maDefs (F + (2*M+9)) c' _ _ _ _ (M+1) 0 (vFwdNat (M+1) x)
        (hvm _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _; exact hstep

/-- ⚠⚠ ANTI-VACUITY: `ma_vFwd_value` COMPUTES.  `vFwd(0, 3)` is `vFirst(3)`: bits 0 and 1 are set,
    so the Toffoli sets bit 2 and the two `CX`s then set bits 3 and 4 — `31`. -/
theorem ma_vFwd_value_is_satisfiable (c : Ctx) :
    SExpr.evalF maDefs 10 c (SExpr.app "vFwd" [SExpr.lit 0, SExpr.lit 3])
      = ((31 : Nat) : ℂ) := by
  have h := ma_vFwd_value 3 0 2 c (SExpr.lit 0) (SExpr.lit 3)
    (fun _ => valN_lit _ _ _ _) (fun _ => valN_lit _ _ _ _)
  have e : vFwdNat 0 3 = 31 := by decide
  rw [e] at h
  exact h

/-! ### the two cell ACTIONS, and their band form — §4c's bridge, applied

⚠ These ARE the `hfin` blocks of §6 and §7, stated once.  `vIntAct I` is `vIntNat I` with `cxAct`
for `cxNat`; the band lemma is four applications of §4c and nothing else. -/

def vFirstAct (f : BasisFn) : BasisFn := cxAct 2 4 (cxAct 2 3 (ccxAct 0 1 2 f))

def vIntAct (I : Nat) (f : BasisFn) : BasisFn :=
  cxAct (3*I+2) (3*(I+1)+1)
    (cxAct (3*I+2) (3*(I+1))
      (cxAct (3*(I-1)+2) (3*I+2)
        (ccxAct (3*I) (3*I+1) (3*I+2) f)))

theorem vFirstAct_band (W v : Nat) (h : 5 ≤ W) :
    vFirstAct (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 v))) (fun _ => false) := by
  show cxAct 2 4 (cxAct 2 3 (ccxAct 0 1 2 _)) = _
  rw [ccxAct_band W 0 1 2 v (by omega) (by omega) (by omega),
      cxAct_band W 2 3 _ (by omega) (by omega),
      cxAct_band W 2 4 _ (by omega) (by omega)]

/-- ⚠ `1 ≤ I` again: at `I = 0` the third cell's control `3*(I-1)+2` is MONUS and collapses onto
    its own target, exactly as in §7. -/
theorem vIntAct_band (W I v : Nat) (hI : 1 ≤ I) (h : 3*I+5 ≤ W) :
    vIntAct I (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (vIntNat I v) (fun _ => false) := by
  show cxAct (3*I+2) (3*(I+1)+1) (cxAct (3*I+2) (3*(I+1))
        (cxAct (3*(I-1)+2) (3*I+2) (ccxAct (3*I) (3*I+1) (3*I+2) _))) = _
  rw [ccxAct_band W (3*I) (3*I+1) (3*I+2) v (by omega) (by omega) (by omega),
      cxAct_band W (3*(I-1)+2) (3*I+2) _ (by omega) (by omega),
      cxAct_band W (3*I+2) (3*(I+1)) _ (by omega) (by omega),
      cxAct_band W (3*I+2) (3*(I+1)+1) _ (by omega) (by omega)]
  rfl

/-! ### the CELL, by cases on the trip -/

/-- the lowered cell at trip `k`: `gidneyFirst` at `k = 0`, `gidneyInterior k` after. -/
noncomputable def fpCell (dim off : Nat) : Nat → BaseCom dim
  | 0 => Com.useq (Com.embedU (BaseUCom.CCX (off+0) (off+1) (off+2)))
           (Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+3)))
                     (Com.embedU (BaseUCom.CNOT (off+2) (off+4))))
  | J+1 => Com.useq (Com.embedU (BaseUCom.CCX (off+3*(J+1)) (off+(3*(J+1)+1)) (off+(3*(J+1)+2))))
             (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*J+2)) (off+(3*(J+1)+2))))
               (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*(J+1)+2)) (off+3*((J+1)+1))))
                         (Com.embedU (BaseUCom.CNOT (off+(3*(J+1)+2)) (off+(3*((J+1)+1)+1))))))

/-- …and its basis action, the same split. -/
def fpAct : Nat → BasisFn → BasisFn
  | 0   => vFirstAct
  | J+1 => vIntAct (J+1)

/-- ★★★★★ **THE LOWERING.**  ⚠ The `if i ≠ 0` cannot be resolved at a symbolic `i`, but inside
    `unrollAsc` the index is a bound `k`, and `cases k` makes `(J+1) != 0` reduce STRUCTURALLY —
    so both branches are `rfl` with no `elab_ite_*` rewriting, exactly as `gidneyLast` does it. -/
theorem gidneyForwardProp_lower (dim off M : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("m", M)]
        (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM)).toBaseCom [] dim [("m", M)] off
      = some ((List.range M).foldl (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] 6 [("i", 0+k), ("m", M)]
            (Circ.ite (GPred.nonzero (GExpr.var "i"))
              (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)
              (Circ.call "gidneyFirst" [] MapExpr.idM))) M).toBaseCom [] dim [("m", M)] off = _
  refine toBaseCom_unrollAsc [] dim [("m", M)] off _ _ ?_ M
  intro k
  rw [Nat.zero_add]
  cases k with
  | zero => rfl
  | succ J => rfl

/-! ### each cell relabels -/

theorem fpCell_zero_basis (dim : Nat) (h : 5 ≤ dim) (f : BasisFn) :
    c_eval (fpCell dim 0 0) (pureOf dim f) = pureOf dim (fpAct 0 f) := by
  show c_eval (Com.embedU (BaseUCom.CNOT (0+2) (0+4)))
        (c_eval (Com.embedU (BaseUCom.CNOT (0+2) (0+3)))
          (c_eval (Com.embedU (BaseUCom.CCX (0+0) (0+1) (0+2)))
            (f_to_vec dim f * (f_to_vec dim f)ᴴ))) = _
  simp only [Nat.zero_add]
  rw [c_eval_ccx_basis dim 0 1 2 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) f]
  rw [c_eval_cx_basis dim 2 3 (by omega) (by omega) (by omega) _]
  rw [c_eval_cx_basis dim 2 4 (by omega) (by omega) (by omega) _]
  rfl

theorem fpCell_succ_basis (dim J : Nat) (h : 3*(J+1)+4 < dim) (f : BasisFn) :
    c_eval (fpCell dim 0 (J+1)) (pureOf dim f) = pureOf dim (fpAct (J+1) f) := by
  show c_eval (Com.embedU (BaseUCom.CNOT (0+(3*(J+1)+2)) (0+(3*((J+1)+1)+1))))
        (c_eval (Com.embedU (BaseUCom.CNOT (0+(3*(J+1)+2)) (0+3*((J+1)+1))))
          (c_eval (Com.embedU (BaseUCom.CNOT (0+(3*J+2)) (0+(3*(J+1)+2))))
            (c_eval (Com.embedU (BaseUCom.CCX (0+3*(J+1)) (0+(3*(J+1)+1)) (0+(3*(J+1)+2))))
              (f_to_vec dim f * (f_to_vec dim f)ᴴ)))) = _
  simp only [Nat.zero_add]
  rw [c_eval_ccx_basis dim (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) f]
  rw [c_eval_cx_basis dim (3*J+2) (3*(J+1)+2) (by omega) (by omega) (by omega) _]
  rw [c_eval_cx_basis dim (3*(J+1)+2) (3*((J+1)+1)) (by omega) (by omega) (by omega) _]
  rw [c_eval_cx_basis dim (3*(J+1)+2) (3*((J+1)+1)+1) (by omega) (by omega) (by omega) _]
  rfl

/-- ★★★★★ `m+1` trips of the loop realise `vFwd(m, ·)` — the ONE-OFF the block's `ensures`
    records.  ⚠ `3*m+5 ≤ W` is what keeps the LAST cell inside the band. -/
theorem vFwd_fold_eq (W jx : Nat) :
    ∀ m, 3*m+5 ≤ W →
      (List.range (m+1)).foldl (fun g k => fpAct k g)
          (writeBits (List.range W) jx (fun _ => false))
        = writeBits (List.range W) (vFwdNat m jx) (fun _ => false) := by
  intro m
  induction m with
  | zero =>
      intro hW
      show fpAct 0 (writeBits (List.range W) jx (fun _ => false)) = _
      exact vFirstAct_band W jx (by omega)
  | succ J ih =>
      intro hW
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      show fpAct (J+1) (writeBits (List.range W) (vFwdNat J jx) (fun _ => false)) = _
      exact vIntAct_band W (J+1) (vFwdNat J jx) (by omega) (by omega)

/-! ### the pins -/

theorem gidneyForwardProp_binders : maGidneyForwardPropReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "m")) (.lit 2))))] := rfl

theorem gidneyForwardProp_assumes : maGidneyForwardPropReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "m")) (.lit 2)))) } := rfl

theorem gidneyForwardProp_ensures : maGidneyForwardPropReq.ensures
    = some { ket := .w (.ketE (.app "vFwd" [SExpr.sub (.var "m") (.lit 1), .var "x"])
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "m")) (.lit 2)))) } := rfl

/-! ### THE ROW -/

set_option maxHeartbeats 4000000 in
theorem gidneyForwardProp_correct (F : Nat) (c : Ctx) (dim M : Nat)
    (hMc : c.lookupVar "m" = (M : ℂ)) (hM1 : 1 ≤ M) (hdim : 3*M+2 ≤ dim) :
    specTriple maGidneyForwardPropReq maDefs (F + (2*(M-1)+8)) c dim
      ((List.range M).foldl (fun acc k => Com.useq acc (fpCell dim 0 k)) Com.cskip) := by
  refine specTriple_of_basis_relabel maGidneyForwardPropReq maDefs (F + (2*(M-1)+8)) c dim _ _ _
    (fun c' => writeBits (List.range (3*M+2))
        (toN (SExpr.evalF maDefs (F + (2*(M-1)+8)) c'
                (SExpr.app "vFwd" [SExpr.sub (SExpr.var "m") (SExpr.lit 1), SExpr.var "x"])))
        (fun _ => false))
    gidneyForwardProp_assumes gidneyForwardProp_ensures rfl rfl ?_
  rw [gidneyForwardProp_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  have hlm : cc.lookupVar "m" = (M : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hMc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvm : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "m") = ((M : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlm
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hpred : ∀ f, SExpr.evalF maDefs f cc (SExpr.sub (SExpr.var "m") (SExpr.lit 1))
      = ((M-1 : Nat) : ℂ) :=
    fun f => valN_sub _ _ _ _ _ M 1 (hvm f) (valN_lit _ _ _ _) hM1
  have hWd : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.add (SExpr.mul (.lit 3) (.var "m")) (.lit 2)) = ((3*M+2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*M) 2
      (valN_mul _ _ _ _ _ 3 M (valN_lit _ _ _ _) (hvm f)) (valN_lit _ _ _ _)
  have hvalue := ma_vFwd_value jx (M-1) F cc _ _ hpred hvx
  have hV : toN (SExpr.evalF maDefs (F + (2*(M-1)+8)) cc
      (SExpr.app "vFwd" [SExpr.sub (SExpr.var "m") (SExpr.lit 1), SExpr.var "x"]))
      = vFwdNat (M-1) jx := valN_toN hvalue
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F + (2*(M-1)+8)) cc _ _ (3*M+2)
      (vFwdNat (M-1) jx) (hWd _) hvalue p hp
    refine ⟨by omega, ?_⟩
    simp only [hV, writeBits_range, if_pos hlt]
    exact hval.symm
  · have hin : basisOf maDefs (F + (2*(M-1)+8)) cc
        (Writer.ketE (SExpr.var "x")
          (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "m")) (.lit 2))))
        (fun _ => false) = writeBits (List.range (3*M+2)) jx (fun _ => false) := by
      simp only [basisOf, wires_range_zero maDefs (F + (2*(M-1)+8)) cc _ (3*M+2) (hWd _),
                 valN_toN (hvx _)]
    rw [hin]
    simp only [hV]
    -- ⚠ BOTH branches of the cell need their wires inside `dim`, and only `k < M` gives that.
    have hloop := c_eval_loop_basis (dim := dim) (fpCell dim 0) fpAct (List.range M)
      (fun k hk f => by
        have hkM := List.mem_range.mp hk
        cases k with
        | zero => exact fpCell_zero_basis dim (by omega) f
        | succ J => exact fpCell_succ_basis dim J (by omega) f)
      (writeBits (List.range (3*M+2)) jx (fun _ => false))
    refine hloop.trans (congrArg (pureOf dim) ?_)
    -- ★ `M` trips, `vFwd (M-1)`: writing `M = m₀+1` makes `(M-1)+1` reduce to `M`.
    obtain ⟨m0, rfl⟩ : ∃ m0, M = m0 + 1 := ⟨M-1, by omega⟩
    exact vFwd_fold_eq (3*(m0+1)+2) jx m0 (by omega)

/-- ★★★★★★ **THE TWO HALVES MEET** over a loop whose cell is a different gadget each trip. -/
theorem gidneyForwardProp_meets_its_spec (F : Nat) (c : Ctx) (dim M : Nat)
    (hMc : c.lookupVar "m" = (M : ℂ)) (hM1 : 1 ≤ M) (hdim : 3*M+2 ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("m", M)]
            (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM)).toBaseCom
              [] dim [("m", M)] 0 = some C) :
    specTriple maGidneyForwardPropReq maDefs (F + (2*(M-1)+8)) c dim C := by
  rw [gidneyForwardProp_lower] at hC
  cases hC
  exact gidneyForwardProp_correct F c dim M hMc hM1 hdim

/-- ⚠⚠ ANTI-VACUITY: `1 ≤ m`, `3*m+2 ≤ dim` and `hC` discharged together at `m = 2`, `dim = 8`,
    with `hC` supplied by the corpus's own lowering. -/
theorem gidneyForwardProp_row_is_satisfiable (F : Nat) (c : Ctx)
    (hc : c.lookupVar "m" = ((2 : Nat) : ℂ)) :
    specTriple maGidneyForwardPropReq maDefs (F + (2*(2-1)+8)) c 8
      ((List.range 2).foldl (fun acc k => Com.useq acc (fpCell 8 0 k)) Com.cskip) :=
  gidneyForwardProp_meets_its_spec F c 8 2 hc (by omega) (by omega) _
    (gidneyForwardProp_lower 8 0 2)


/-! ## §11 ★★★★★★ `gidneyForward` — THE FIRST **COMPOSITE** ROW, AND IT NEEDS NO FRAME RULE

```
gadget gidneyForward[q: 3*n](n):
  gidneyForwardProp(n-1) @ id()
  gidneyLast(n-1)        @ id()
ensures {{ |vLast(n-1, vFwd(n-2, x))⟩_q[0, 3*n) }}
```

★ Every row before this had a body of GATES; this one's body is two gadget CALLS.  `elabAt` inlines
both — `Circ.seq` of the two elaborations, `rfl` — and `Circ.toBaseCom`'s `.seq` arm turns that into
one `Com.useq`.

⚠⚠ **AND IT IS DELIBERATELY *NOT* PROVED BY COMPOSING THE TWO SUB-TRIPLES.**  `gidneyForwardProp`'s
own band is `q[0, 3*(n-1)+2)` = `q[0, 3*n-1)` — ONE WIRE NARROWER than this block's `q[0, 3*n)`.
Chaining the two `specTriple`s would therefore need a band-WIDENING (frame) rule, which does not
exist and would be a second rail if written here.  Proved directly on the OUTER band instead, the
row costs one `c_eval_loop_basis` and one cell: the loop's `hcell` and `vFwd_fold_eq` are reused
verbatim from §10 at the wider `W`, because both were stated at an arbitrary band width for exactly
this reason.

⚠ The `ensures` is a NESTED `define` call, `vLast(n-1, vFwd(n-2, x))`, which is the shape §8 was
built for: `toN` is lossy, so the inner `vFwd` must deliver an ℂ VALUE to the outer `vLast`, not a
`toN`.  Fuel `F + (2*J+9)` at `n = J+2`: `ma_vLast_value` wants its arguments at `+5`, and
`(F + (2*J+3)) + 5 = F + (2*J+8)` is `ma_vFwd_value`'s bound at `m = J` exactly.

★ `n` is written `J+2`, which IS the block's `requires 2 ≤ n` — the same device `gidneyLast` uses
for `1 ≤ i`, and what makes `n-1` and `n-2` reduce instead of staying monus. -/

/-- the basis action of the `gidneyLast` cell — `vLastNat` with `cxAct` for `cxNat`. -/
def vLastAct (I : Nat) (f : BasisFn) : BasisFn :=
  cxAct (3*(I-1)+2) (3*I+2) (ccxAct (3*I) (3*I+1) (3*I+2) f)

theorem vLastAct_band (W I v : Nat) (hI : 1 ≤ I) (h : 3*I+3 ≤ W) :
    vLastAct I (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (vLastNat I v) (fun _ => false) := by
  show cxAct (3*(I-1)+2) (3*I+2) (ccxAct (3*I) (3*I+1) (3*I+2) _) = _
  rw [ccxAct_band W (3*I) (3*I+1) (3*I+2) v (by omega) (by omega) (by omega),
      cxAct_band W (3*(I-1)+2) (3*I+2) _ (by omega) (by omega)]
  rfl

/-- the lowered `gidneyLast` cell, as a function of its index. -/
noncomputable def glCell (dim off I : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CCX (off+3*I) (off+(3*I+1)) (off+(3*I+2))))
           (Com.embedU (BaseUCom.CNOT (off+(3*(I-1)+2)) (off+(3*I+2))))

theorem glCell_basis (dim I : Nat) (hI : 1 ≤ I) (h : 3*I+2 < dim) (f : BasisFn) :
    c_eval (glCell dim 0 I) (pureOf dim f) = pureOf dim (vLastAct I f) := by
  show c_eval (Com.embedU (BaseUCom.CNOT (0+(3*(I-1)+2)) (0+(3*I+2))))
        (c_eval (Com.embedU (BaseUCom.CCX (0+3*I) (0+(3*I+1)) (0+(3*I+2))))
          (f_to_vec dim f * (f_to_vec dim f)ᴴ)) = _
  simp only [Nat.zero_add]
  rw [c_eval_ccx_basis dim (3*I) (3*I+1) (3*I+2) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) f]
  rw [c_eval_cx_basis dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) _]
  rfl

/-! ### the pins -/

theorem gidneyForward_binders : maGidneyForwardReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.mul (.lit 3) (.var "n"))))] := rfl

theorem gidneyForward_assumes : maGidneyForwardReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.mul (.lit 3) (.var "n")))) } := rfl

theorem gidneyForward_ensures : maGidneyForwardReq.ensures
    = some { ket := .w (.ketE
        (.app "vLast" [SExpr.sub (.var "n") (.lit 1),
                       SExpr.app "vFwd" [SExpr.sub (.var "n") (.lit 2), .var "x"]])
        (.range .q (.lit 0) (SExpr.mul (.lit 3) (.var "n")))) } := rfl

/-- ★★★★★ **A BODY OF TWO CALLS LOWERS TO ONE `useq`.**  ⚠ The inner calls run at fuel 6 and their
    loop cells at 4 — NOT the 8 and 6 of §10 — so `gidneyForwardProp_lower` does not apply and the
    `unrollAsc` bridge is re-applied here at the fuel this context actually supplies. -/
theorem gidneyForward_lower (dim off J : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("n", J+2)]
        (Circ.call "gidneyForward" [GExpr.var "n"] MapExpr.idM)).toBaseCom
          [] dim [("n", J+2)] off
      = some (Com.useq
          ((List.range (J+1)).foldl (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip)
          (glCell dim off (J+1))) := by
  have hA : (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt maGadgets [] 4 [("i", 0+k), ("n", J+2)]
          (Circ.ite (GPred.nonzero (GExpr.var "i"))
            (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)
            (Circ.call "gidneyFirst" [] MapExpr.idM))) (J+1)).toBaseCom [] dim [("n", J+2)] off
      = some ((List.range (J+1)).foldl
                (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip) := by
    refine toBaseCom_unrollAsc [] dim [("n", J+2)] off _ _ ?_ (J+1)
    intro k
    rw [Nat.zero_add]
    cases k with
    | zero => rfl
    | succ K => rfl
  have hB : (FormalRV.QParam.elabAt maGadgets [] 6 [("n", J+2)]
        (Circ.call "gidneyLast" [GExpr.lit (J+1)] MapExpr.idM)).toBaseCom [] dim [("n", J+2)] off
      = some (glCell dim off (J+1)) := rfl
  show (match (FormalRV.QParam.unrollAsc
                (fun k => FormalRV.QParam.elabAt maGadgets [] 4 [("i", 0+k), ("n", J+2)]
                  (Circ.ite (GPred.nonzero (GExpr.var "i"))
                    (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)
                    (Circ.call "gidneyFirst" [] MapExpr.idM))) (J+1)).toBaseCom
                  [] dim [("n", J+2)] off,
              (FormalRV.QParam.elabAt maGadgets [] 6 [("n", J+2)]
                (Circ.call "gidneyLast" [GExpr.lit (J+1)] MapExpr.idM)).toBaseCom
                  [] dim [("n", J+2)] off with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [hA, hB]

/-! ### THE ROW -/

set_option maxHeartbeats 4000000 in
theorem gidneyForward_correct (F : Nat) (c : Ctx) (dim J : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ)) (hdim : 3*(J+2) ≤ dim) :
    specTriple maGidneyForwardReq maDefs (F + (2*J+9)) c dim
      (Com.useq
        ((List.range (J+1)).foldl (fun acc k => Com.useq acc (fpCell dim 0 k)) Com.cskip)
        (glCell dim 0 (J+1))) := by
  refine specTriple_of_basis_relabel maGidneyForwardReq maDefs (F + (2*J+9)) c dim _ _ _
    (fun c' => writeBits (List.range (3*(J+2)))
        (toN (SExpr.evalF maDefs (F + (2*J+9)) c'
                (SExpr.app "vLast" [SExpr.sub (SExpr.var "n") (SExpr.lit 1),
                  SExpr.app "vFwd" [SExpr.sub (SExpr.var "n") (SExpr.lit 2), SExpr.var "x"]])))
        (fun _ => false))
    gidneyForward_assumes gidneyForward_ensures rfl rfl ?_
  rw [gidneyForward_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  have hln : cc.lookupVar "n" = ((J+2 : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvn : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "n") = ((J+2 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hln
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hn1 : ∀ f, SExpr.evalF maDefs f cc (SExpr.sub (SExpr.var "n") (SExpr.lit 1))
      = ((J+1 : Nat) : ℂ) := by
    intro f
    have h := valN_sub maDefs f cc _ _ (J+2) 1 (hvn f) (valN_lit _ _ _ _) (by omega)
    simpa using h
  have hn2 : ∀ f, SExpr.evalF maDefs f cc (SExpr.sub (SExpr.var "n") (SExpr.lit 2))
      = ((J : Nat) : ℂ) := by
    intro f
    have h := valN_sub maDefs f cc _ _ (J+2) 2 (hvn f) (valN_lit _ _ _ _) (by omega)
    simpa using h
  have hWd : ∀ f, SExpr.evalF maDefs f cc (SExpr.mul (.lit 3) (.var "n"))
      = ((3*(J+2) : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 3 (J+2) (valN_lit _ _ _ _) (hvn f)
  -- ⚠ the INNER `define` delivers an ℂ value, not a `toN` — §8's whole point.
  have hfwd : SExpr.evalF maDefs (F + (2*J+8)) cc
      (SExpr.app "vFwd" [SExpr.sub (SExpr.var "n") (SExpr.lit 2), SExpr.var "x"])
      = ((vFwdNat J jx : Nat) : ℂ) := ma_vFwd_value jx J F cc _ _ hn2 hvx
  have hvalue : SExpr.evalF maDefs (F + (2*J+9)) cc
      (SExpr.app "vLast" [SExpr.sub (SExpr.var "n") (SExpr.lit 1),
        SExpr.app "vFwd" [SExpr.sub (SExpr.var "n") (SExpr.lit 2), SExpr.var "x"]])
      = ((vLastNat (J+1) (vFwdNat J jx) : Nat) : ℂ) := by
    have e : F + (2*J+9) = (F + (2*J+3)) + 6 := by omega
    rw [e]
    refine ma_vLast_value (F + (2*J+3)) cc _ _ (J+1) (vFwdNat J jx) (hn1 _) ?_ (by omega)
    have e2 : (F + (2*J+3)) + 5 = F + (2*J+8) := by omega
    rw [e2]; exact hfwd
  have hV : toN (SExpr.evalF maDefs (F + (2*J+9)) cc
      (SExpr.app "vLast" [SExpr.sub (SExpr.var "n") (SExpr.lit 1),
        SExpr.app "vFwd" [SExpr.sub (SExpr.var "n") (SExpr.lit 2), SExpr.var "x"]]))
      = vLastNat (J+1) (vFwdNat J jx) := valN_toN hvalue
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F + (2*J+9)) cc _ _ (3*(J+2))
      (vLastNat (J+1) (vFwdNat J jx)) (hWd _) hvalue p hp
    refine ⟨by omega, ?_⟩
    simp only [hV, writeBits_range, if_pos hlt]
    exact hval.symm
  · have hin : basisOf maDefs (F + (2*J+9)) cc
        (Writer.ketE (SExpr.var "x")
          (Band.range Space.q (SExpr.lit 0) (SExpr.mul (.lit 3) (.var "n"))))
        (fun _ => false) = writeBits (List.range (3*(J+2))) jx (fun _ => false) := by
      simp only [basisOf, wires_range_zero maDefs (F + (2*J+9)) cc _ (3*(J+2)) (hWd _),
                 valN_toN (hvx _)]
    rw [hin]
    simp only [hV]
    -- ★ §10's loop machinery, reused VERBATIM at the WIDER band — no frame rule needed.
    have hloop := c_eval_loop_basis (dim := dim) (fpCell dim 0) fpAct (List.range (J+1))
      (fun k hk f => by
        have hkM := List.mem_range.mp hk
        cases k with
        | zero => exact fpCell_zero_basis dim (by omega) f
        | succ K => exact fpCell_succ_basis dim K (by omega) f)
      (writeBits (List.range (3*(J+2))) jx (fun _ => false))
    have hfold : (List.range (J+1)).foldl (fun g k => fpAct k g)
        (writeBits (List.range (3*(J+2))) jx (fun _ => false))
        = writeBits (List.range (3*(J+2))) (vFwdNat J jx) (fun _ => false) :=
      vFwd_fold_eq (3*(J+2)) jx J (by omega)
    show c_eval (glCell dim 0 (J+1)) (c_eval _ (pureOf dim _)) = _
    rw [hloop, hfold, glCell_basis dim (J+1) (by omega) (by omega) _]
    exact congrArg (pureOf dim)
      (vLastAct_band (3*(J+2)) (J+1) (vFwdNat J jx) (by omega) (by omega))

/-- ★★★★★★ **THE TWO HALVES MEET** over a body of two gadget CALLS. -/
theorem gidneyForward_meets_its_spec (F : Nat) (c : Ctx) (dim J : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ)) (hdim : 3*(J+2) ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("n", J+2)]
            (Circ.call "gidneyForward" [GExpr.var "n"] MapExpr.idM)).toBaseCom
              [] dim [("n", J+2)] 0 = some C) :
    specTriple maGidneyForwardReq maDefs (F + (2*J+9)) c dim C := by
  rw [gidneyForward_lower] at hC
  cases hC
  exact gidneyForward_correct F c dim J hNc hdim

/-- ⚠⚠ ANTI-VACUITY: `2 ≤ n`, `3*n ≤ dim` and `hC` discharged together at the SMALLEST legal
    setting, `n = 2`, `dim = 6`, with `hC` from the corpus's own lowering. -/
theorem gidneyForward_row_is_satisfiable (F : Nat) (c : Ctx)
    (hc : c.lookupVar "n" = ((2 : Nat) : ℂ)) :
    specTriple maGidneyForwardReq maDefs (F + (2*0+9)) c 6
      (Com.useq
        ((List.range 1).foldl (fun acc k => Com.useq acc (fpCell 6 0 k)) Com.cskip)
        (glCell 6 0 1)) :=
  gidneyForward_meets_its_spec F c 6 0 hc (by omega) _ (gidneyForward_lower 6 0 0)


/-! ## §12 ★★★★★ THE SHARED HALF OF THE FOUR **MEASURING** ROWS

★ §6–§11 are all `pureOf → pureOf` relabels.  The four rows below (§13–§16) are the lane's RELEASE
cells: each one measures a carry wire into a record slot and feeds the outcome back through
`X; CZ; X; X`.  Their output is an honest two-term MIXTURE — `MeasAdderState.StL_release_refuted`
PROVES that no basis-function ledger entry exists for a release cell — so
`CorpusRail.specTriple_of_basis_relabel`, whose last hypothesis is `c_eval C ρin = pureOf …`,
CANNOT carry any of them.

★★ **AND THE ROWS ARE STILL TRUE, BECAUSE `specTriple`'s `ensures` IS A *WRITER*.**  A bare writer
names a BAND and constrains that band only; the two mixture legs differ exactly at the record slot,
which every one of these blocks keeps OFF its band by a `requires`.  So what a released row owes is
one-sided SUPPORT on the band, and that is what the driver below asks for.

⚠ Exactly two things are common to all four and both live here: the `relV` `define` (§12a), which
is the ARITHMETIC of a release, and the support driver (§12b).  Each row still refines the driver
its own way — §13a takes a bare `satisfiesWriter`, §16f takes an explicit `∃ σ` mixture — so §12b
is the common denominator, not the only one. -/

open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParamSpec.Grover (ZeroAt)
open FormalRV.QParamSpec.MeasAdderAncilla (OneAt projAt_conj_comm projAt_conj_proj proj_X_swap
  zeroAt_release_cell zeroAt_X_of_oneAt)
open FormalRV.QParamSpec.MeasAdder (maFix maFix_toBaseCom maFix_fixes_smul_pureOf
  mxInto_chan_mixture)

/-! ### §12a ★★★★★ `relV` — THE RELEASE `define`, PINNED AND READ AS A VALUE

⚠ `relV(w,x) = if bit(x,w) = 1 then x - 2^w else x` CLEARS bit `w`; that is the `define` every
release cell realises, and `CorpusRail.flip_eq_xor` is again the bridge from the corpus's
ARITHMETIC spelling to the bitwise one.  ★ ONE copy — §13, §14, §15 and §16 all read it, and four
copies of the same `_lookup`/`_unfold`/`_value` chain would be four chances to drift. -/

abbrev relVBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (SExpr.app "bit" [.var "x", .var "w"]) (.lit 1)
    (SExpr.sub (.var "x") (SExpr.pow (.lit 2) (.var "w"))) (.var "x")

theorem relV_lookup : maDefs.find? (fun p => p.1 == "relV")
    = some ("relV", { params := ["w","x"], body := relVBody }) := rfl

/-- the Nat reading of `relV` — CLEARING one bit.  ★ It is `cxNat w w`, so §4b's `testBit_cxNat`
    is the only bit lemma needed. -/
def relNat (w x : Nat) : Nat := if Nat.testBit x w then x ^^^ 2 ^ w else x

theorem relNat_eq_cxNat (w x : Nat) : relNat w x = cxNat w w x := rfl

theorem testBit_relNat (w x j : Nat) :
    Nat.testBit (relNat w x) j = if j = w then false else Nat.testBit x j := by
  rw [relNat_eq_cxNat, testBit_cxNat]
  by_cases h : j = w
  · subst h; simp
  · rw [if_neg h, decide_eq_false (fun hh => h hh.symm)]; simp

/-- ★ a release CLEARS its own wire — the half of `testBit_relNat` the `ensures` cells read at the
    measured wire. -/
theorem relNat_bit_self (w x : Nat) : Nat.testBit (relNat w x) w = false := by
  rw [testBit_relNat]; simp

/-- …and leaves every OTHER wire exactly as it found it — the half the rest of the band reads. -/
theorem relNat_bit_other (w x j : Nat) (h : j ≠ w) :
    Nat.testBit (relNat w x) j = Nat.testBit x j := by
  rw [testBit_relNat, if_neg h]


theorem ma_relV_unfold (F : Nat) (c : Ctx) (W X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "relV" [W, X])
      = SExpr.evalF maDefs F
          { c with vars := [("w", SExpr.evalF maDefs F c W),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          relVBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [relV_lookup]
  rfl

/-- ★★★ the corpus's ARITHMETIC release IS a bit CLEAR — same `flip_eq_xor` bridge as `flip`, and
    the `true` branch is where `valN_sub`'s `2^w ≤ x` is discharged. -/
theorem ma_relV_value (F : Nat) (c : Ctx) (W X : SExpr) (w x : Nat)
    (hw : SExpr.evalF maDefs (F+1) c W = (w : ℂ))
    (hx : SExpr.evalF maDefs (F+1) c X = (x : ℂ)) :
    SExpr.evalF maDefs (F+2) c (SExpr.app "relV" [W, X]) = ((relNat w x : Nat) : ℂ) := by
  rw [ma_relV_unfold (F+1) c W X, hw, hx]
  set c' : Ctx := { c with vars := [("w", (w:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvw : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "w") = (w : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hpow : SExpr.evalF maDefs (F+1) c' (SExpr.pow (.lit 2) (.var "w")) = ((2 ^ w : Nat) : ℂ) :=
    valN_pow maDefs (F+1) c' _ _ 2 w (valN_lit _ _ _ _) (hvw (F+1))
  refine valN_iteCmp_eq maDefs (F+1) c' _ _ _ _
    (if Nat.testBit x w then 1 else 0) 1 (relNat w x)
    (ma_bit_value F c' (.var "x") (.var "w") x w (hvx F) (hvw F))
    (valN_lit _ _ _ _) ?_ ?_
  · intro hcond
    have hb : Nat.testBit x w = true := by
      by_cases h : Nat.testBit x w
      · exact h
      · simp [h] at hcond
    rw [valN_sub maDefs (F+1) c' _ _ x (2 ^ w) (hvx (F+1)) hpow
          (two_pow_le_of_testBit x w hb)]
    have hfx := flip_eq_xor x w
    rw [hb, if_pos rfl] at hfx
    rw [show relNat w x = x ^^^ 2 ^ w by unfold relNat; rw [hb]; simp, ← hfx]
  · intro hcond
    have hb : Nat.testBit x w = false := by
      by_cases h : Nat.testBit x w
      · simp [h] at hcond
      · simpa using h
    rw [show relNat w x = x by unfold relNat; rw [hb]; simp]
    exact hvx (F+1)

/-! ### §12b ★★★★★★ THE **MEASURING** DRIVER — a released row is a per-wire SUPPORT claim

⚠⚠ `CorpusRail.specTriple_of_basis_relabel` DOES NOT REACH THIS ROW, and that is not a gap in the
rail: it demands `c_eval C (pureOf …) = pureOf …`, i.e. a PURE output, and this gadget's output is
a two-term MIXTURE — the record wire `c[cb]` carries the measurement outcome, so the two branches
differ at that wire.  What survives is `satisfiesWriter`, which constrains only the band the
`ensures` NAMES; the mixture lives entirely off that band.

★ So the driver here asks for exactly the fact `satisfiesWriter_of_support` consumes, and it is the
same one-sided per-wire statement (`proj w dim b * σ = σ`) the release calculus already produces. -/
theorem specTriple_of_basis_support
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre post : Writer)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpre : isBasisWriter pre = true)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        Writer.proj de fuel c' dim post
            * c_eval C (pureOf dim (basisOf de fuel c' pre (fun _ => false)))
          = c_eval C (pureOf dim (basisOf de fuel c' pre (fun _ => false))))) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ hpre]
  show satisfiesWriter de fuel c' dim post (c_eval C (pureOf dim _))
  exact satisfiesWriter_of_support _ _ _ _ _ _
    (c_eval_conjTranspose C _ (outer_conjTranspose _)) hc'


/-! ## §13 ★★★★★★ `gidneyMeasLastRev` — THE LANE'S FIRST **MEASURING** ROW

```
gadget gidneyMeasLastRev[q: 3*i+3, c: cb+1](i, cb):
  if i ≠ 0: CX(3*(i-1)+2, 3*i+2)
  H(3*i+2)
  measure 3*i+2 ↦ c[cb]
  when c[cb]: X(3*i+1); CZ(3*i, 3*i+1); X(3*i+1); X(3*i+2)
ensures {{ |vMLast(i, x)⟩_q[0, 3*i+3) }}
```

★ Every row in §6–§11 is a `pureOf → pureOf` relabel.  **THIS ONE IS NOT, AND CANNOT BE**:
`MeasAdderState.StL_release_refuted` PROVES that no basis-function ledger entry exists for the
release cell — `H` makes the outcome genuinely 50/50, the outcome is written to slot `cb`, and NO
later gate clears it, so the output is an honest two-term mixture.  ⇒ `specTriple_of_basis_relabel`
is unavailable here and §13a supplies the weaker driver the row actually needs.

★★ **AND THE ROW IS STILL TRUE, BECAUSE `specTriple`'s `ensures` IS A *WRITER*.**  A bare writer
names a BAND and constrains that band only.  The two mixture legs differ exactly at wire `cb`,
which lies OUTSIDE `q[0, 3*i+3)`; on the band they are the same assignment.  So the obligation is
one-sided support at each leg, and `satisfiesWriter_of_support` + `writer_proj_support` close it.

⚠ **THE BLOCK'S `requires 3*i + 3 ≤ cb` IS LOAD-BEARING TWICE**, and both are places where the row
would be FALSE without it:
  1. `mxInto_chan_mixture` demands `f s = false` — a record write is `s := s XOR outcome`, so on a
     slot that is already set the two cancel, the guard reads `false`, and the reset NEVER FIRES.
     `hg1cb` is that fact, and it holds because `cb` is above the band the `assumes` writes.
  2. the `ensures` cells all have `p.1 < 3*i+3 ≤ cb`, which is what makes the `update … cb true`
     leg agree with the band — i.e. what makes the outcome bit INVISIBLE to the writer.

★ `i` is written `J+1`, which IS the block's `requires 1 ≤ i` — the same device `gidneyLast` (§8)
uses, and what makes the compile-time `if i ≠ 0` reduce STRUCTURALLY so the lowering stays a `rfl`.
At `i = 0` the prefix would be `CX(2,2)`, a self-loop, and `c_eval_cx_basis`'s `c ≠ t` is exactly
what rules it out. -/

/-! ### §13a ★★★★★ THE DRIVER FOR A NON-RELABELLING ROW

`specTriple_of_basis_relabel` bakes in `c_eval C (pureOf …) = pureOf (act …)`.  This is the same
theorem with that conjunct REMOVED: it does the `underBinders` / `asWriter` / `toVec_of_isBasis`
plumbing and hands the row a bare `satisfiesWriter` goal, which a mixture can meet. -/

theorem specTriple_of_writer_support
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre post : Writer)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpre : isBasisWriter pre = true)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        satisfiesWriter de fuel c' dim post
          (c_eval C (pureOf dim (basisOf de fuel c' pre (fun _ => false)))))) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ hpre]
  exact hc'

/-! ### §13b ★★★★★ `vMLast` — THE ARITHMETIC HALF

⚠ `vMLast(i,x) = relV(3*i+2, cxV(3*(i-1)+2, 3*i+2, x))`: the prefix `CX`, and then the RELEASE of
the carry wire.  `relV` — the arithmetic of that release — is read once in §12a and reused here;
what is left below is the outer `vMLast` layer and the fuel that carries it. -/

abbrev vMLastBody : SExpr :=
  SExpr.app "relV"
    [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
     SExpr.app "cxV"
       [SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2),
        SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
        .var "x"]]

theorem vMLast_lookup : maDefs.find? (fun p => p.1 == "vMLast")
    = some ("vMLast", { params := ["i","x"], body := vMLastBody }) := rfl

theorem ma_vMLast_unfold (F : Nat) (c : Ctx) (I X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vMLast" [I, X])
      = SExpr.evalF maDefs F
          { c with vars := [("i", SExpr.evalF maDefs F c I),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vMLastBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vMLast_lookup]
  rfl

/-- the Nat reading of the file's `vMLast` — pinned to the parse by `ma_vMLast_value`. -/
def vMLastNat (I x : Nat) : Nat :=
  relNat (3*I+2) (cxNat (3*(I-1)+2) (3*I+2) x)

/-- ★★★★★ `vMLast` IS the body of `gidneyMeasLastRev`, as arithmetic.  Six `.app` levels deep —
    the same depth as `vLast` (§8), because `relV`'s two levels replace `ccxV`'s two. -/
theorem ma_vMLast_value (F : Nat) (c : Ctx) (Ie Xe : SExpr) (I x : Nat)
    (hI : SExpr.evalF maDefs (F+5) c Ie = (I : ℂ))
    (hx : SExpr.evalF maDefs (F+5) c Xe = (x : ℂ))
    (hI1 : 1 ≤ I) :
    SExpr.evalF maDefs (F+6) c (SExpr.app "vMLast" [Ie, Xe]) = ((vMLastNat I x : Nat) : ℂ) := by
  rw [ma_vMLast_unfold (F+5) c Ie Xe, hI, hx]
  set c' : Ctx := { c with vars := [("i", (I:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvi : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have e3i : ∀ f, SExpr.evalF maDefs f c' (SExpr.mul (.lit 3) (.var "i")) = ((3*I : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 3 I (valN_lit _ _ _ _) (hvi f)
  have eA : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2)) = ((3*I+2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*I) 2 (e3i f) (valN_lit _ _ _ _)
  -- ⚠ `3*(i-1)+2` is MONUS at `i = 0`; `valN_sub` cannot fire without the block's `requires 1 ≤ i`.
  have eC : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2))
      = ((3*(I-1)+2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*(I-1)) 2
      (valN_mul _ _ _ _ _ 3 (I-1) (valN_lit _ _ _ _)
        (valN_sub _ _ _ _ _ I 1 (hvi f) (valN_lit _ _ _ _) hI1)) (valN_lit _ _ _ _)
  have h1 := ma_cxV_value F c' _ _ _ (3*(I-1)+2) (3*I+2) x (eC (F+3)) (eA (F+3)) (hvx (F+3))
  exact ma_relV_value (F+3) c' _ _ (3*I+2) (cxNat (3*(I-1)+2) (3*I+2) x) (eA (F+4)) h1

/-! ### §13c the spec pins -/

theorem gidneyMeasLastRev_binders : maGidneyMeasLastRevReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3))))] := rfl

theorem gidneyMeasLastRev_assumes : maGidneyMeasLastRevReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)))) } := rfl

theorem gidneyMeasLastRev_ensures : maGidneyMeasLastRevReq.ensures
    = some { ket := .w (.ketE (.app "vMLast" [.var "i", .var "x"])
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)))) } := rfl

/-! ### §13d ★★★ THE LOWERING, WITH THE COMPILE-TIME BRANCH RESOLVED

⚠ Note the asymmetry, which is `toBaseCom`'s: the QUBIT indices carry `off`, the RECORD slot `cb`
does NOT.  Same shape `mz_lower` records in the Primer lane, and it is why a gadget's `c[cb]` is a
bare wire in the caller's classical space. -/

theorem gidneyMeasLastRev_lower (dim off J CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("i", J+1), ("cb", CB)]
        (Circ.call "gidneyMeasLastRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("i", J+1), ("cb", CB)] off
      = some (Com.useq
          (Com.embedU (BaseUCom.CNOT (off+(3*J+2)) (off+(3*(J+1)+2))))
          (Com.useq (Com.embedU (BaseUCom.H (off+(3*(J+1)+2))))
            (Com.useq (Com.meas (off+(3*(J+1)+2)) (Com.embedU (BaseUCom.X CB)) Com.cskip)
              (Com.meas CB
                (Com.useq (Com.embedU (BaseUCom.X (off+(3*(J+1)+1))))
                  (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
                      (off+(3*(J+1))) (off+(3*(J+1)+1)) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                    (Com.useq (Com.embedU (BaseUCom.X (off+(3*(J+1)+1))))
                              (Com.embedU (BaseUCom.X (off+(3*(J+1)+2)))))))
                Com.cskip)))) := rfl

/-! ### §13e THE FIXUP IS INERT — borrowed, not re-derived

★ `CZ(a,b)` parses to `Circ.ctrl a (Circ.Rz b (.lit 0))` (`Parser.lean:1281`), so the corpus's
`X(3i+1); CZ(3i,3i+1); X(3i+1)` IS `MeasAdderState.maFix (3i) (3i+1)` — the same `Circ`, and
`maFix_fixes_smul_pureOf` is the same theorem.  Nothing about the phase is re-proved here. -/

/-- the lowered `X t ; CZ r t ; X t` — the corpus's `when` body MINUS the reset. -/
noncomputable def mlrFix (dim I : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
    (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz (3*I) (3*I+1)
        (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
      (Com.embedU (BaseUCom.X (3*I+1))))

theorem mlrFix_fixes (dim I : Nat) (hd : 3*I+1 < dim) (z : ℂ) (g : Nat → Bool) :
    c_eval (mlrFix dim I) (z • pureOf dim g) = z • pureOf dim g := by
  have h : c_eval
      (Com.useq (Com.embedU (BaseUCom.X (0 + (3*I+1))))
        (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
            (0 + 3*I) (0 + (3*I+1)) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
          (Com.embedU (BaseUCom.X (0 + (3*I+1)))))) (z • pureOf dim g) = z • pureOf dim g :=
    maFix_fixes_smul_pureOf dim [] ([] : VarEnv) 0 (GExpr.lit (3*I)) (GExpr.lit (3*I+1))
      (by show 0 + 3*I < dim; omega) (by show 0 + (3*I+1) < dim; omega)
      (by show 3*I ≠ 3*I+1; omega) _
      (maFix_toBaseCom dim [] ([] : VarEnv) 0 (GExpr.lit (3*I)) (GExpr.lit (3*I+1))) z g
  simp only [Nat.zero_add] at h
  exact h

/-! ### §13f ★★★★★★ THE ROW

★ Three steps and nothing else: the prefix `CX` relabels (§2 + §4c), `mxInto_chan_mixture` runs the
release EXACTLY (it is stated on the LOWERED term, so it is genv-free and citable here), and the
released assignment IS the band write of the `ensures` value (§9c's `update_writeBits_range`, whose
`hO` comes from `testBit_relNat`).

⚠ `mxInto_chan_mixture` wants the `when` body as `Com.useq Pc (X q)`; the parser right-nests, so
the lowered body is `A ⨾ (B ⨾ (C ⨾ D))`.  The two `Com`s are NOT equal — but `c_eval` of both
reduces to `c_eval D ∘ c_eval C ∘ c_eval B ∘ c_eval A`, so the `have hmix : … := …` below is a
DEFEQ re-association and no `c_useq_assoc` rewriting is needed. -/

set_option maxHeartbeats 4000000 in
theorem gidneyMeasLastRev_correct (F : Nat) (c : Ctx) (dim I CB : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I)
    (hdim : 3*I+3 ≤ dim) (hcbd : CB + 1 ≤ dim) (hcb : 3*I+3 ≤ CB) :
    specTriple maGidneyMeasLastRevReq maDefs (F+6) c dim
      (Com.useq
        (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (Com.useq (Com.embedU (BaseUCom.H (3*I+2)))
          (Com.useq (Com.meas (3*I+2) (Com.embedU (BaseUCom.X CB)) Com.cskip)
            (Com.meas CB
              (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
                (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
                    (3*I) (3*I+1) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                  (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
                            (Com.embedU (BaseUCom.X (3*I+2))))))
              Com.cskip)))) := by
  refine specTriple_of_writer_support maGidneyMeasLastRevReq maDefs (F+6) c dim _ _ _
    gidneyMeasLastRev_assumes gidneyMeasLastRev_ensures rfl ?_
  rw [gidneyMeasLastRev_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  -- `i` and `cb` are GADGET PARAMETERS, not spec binders: they survive `withVar "x"` untouched.
  have hli : cc.lookupVar "i" = (I : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hIc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvi : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ hli
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hN : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)) = ((3*I+3 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*I) 3
      (valN_mul _ _ _ _ _ 3 I (valN_lit _ _ _ _) (hvi f)) (valN_lit _ _ _ _)
  have hvalue : SExpr.evalF maDefs (F+6) cc (SExpr.app "vMLast" [SExpr.var "i", SExpr.var "x"])
      = ((vMLastNat I jx : Nat) : ℂ) :=
    ma_vMLast_value F cc (SExpr.var "i") (SExpr.var "x") I jx (hvi (F+5)) (hvx (F+5)) hI1
  -- the three basis assignments: in, after the prefix CX, and after the release
  set g0 := writeBits (List.range (3*I+3)) jx (fun _ => false) with hg0
  set V := cxNat (3*(I-1)+2) (3*I+2) jx with hVdef
  set g1 := writeBits (List.range (3*I+3)) V (fun _ => false) with hg1
  set h0 := writeBits (List.range (3*I+3)) (vMLastNat I jx) (fun _ => false) with hh0
  have hin : basisOf maDefs (F+6) cc
      (Writer.ketE (SExpr.var "x")
        (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3))))
      (fun _ => false) = g0 := by
    simp only [basisOf, wires_range_zero maDefs (F+6) cc _ (3*I+3) (hN (F+6)),
               valN_toN (hvx (F+6)), hg0]
  -- ⚠ `3*(I-1)+2 ≠ 3*I+2` is `requires 1 ≤ i`: at `i = 0` the monus aliases control onto target.
  have hcx : c_eval (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)) : BaseCom dim)
      (pureOf dim g0) = pureOf dim g1 := by
    rw [show pureOf dim g0 = f_to_vec dim g0 * (f_to_vec dim g0)ᴴ from rfl,
        c_eval_cx_basis dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) g0]
    exact congrArg (pureOf dim) (cxAct_band (3*I+3) (3*(I-1)+2) (3*I+2) jx (by omega) (by omega))
  -- ★ THE RECORD SLOT STARTS CLEAR.  This IS `requires 3*i+3 ≤ cb`.
  have hg1cb : g1 CB = false := by rw [hg1, writeBits_range, if_neg (by omega)]
  -- the release, exactly — a TWO-TERM MIXTURE, not a `pureOf`
  have hmix : c_eval
      (Com.useq (Com.embedU (BaseUCom.H (3*I+2)))
        (Com.useq (Com.meas (3*I+2) (Com.embedU (BaseUCom.X CB)) Com.cskip)
          (Com.meas CB
            (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
              (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
                  (3*I) (3*I+1) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
                          (Com.embedU (BaseUCom.X (3*I+2))))))
            Com.cskip)) : BaseCom dim) (pureOf dim g1)
      = ((1 : ℂ)/2) • pureOf dim (update (update g1 (3*I+2) false) CB true)
        + ((1 : ℂ)/2) • pureOf dim (update g1 (3*I+2) false) :=
    mxInto_chan_mixture dim (3*I+2) CB (by omega) (by omega) (by omega) (mlrFix dim I)
      (fun z g => mlrFix_fixes dim I (by omega) z g) g1 hg1cb
  -- …and the RELEASED assignment IS the band write of the `ensures` value
  have hclear : update g1 (3*I+2) false = h0 := by
    have hO : ∀ j, j ≠ 3*I+2 → Nat.testBit (vMLastNat I jx) j = Nat.testBit V j := by
      intro j hj
      show Nat.testBit (relNat (3*I+2) V) j = _
      rw [testBit_relNat, if_neg hj]
    have hb : Nat.testBit (vMLastNat I jx) (3*I+2) = false := relNat_bit_self (3*I+2) V
    have hu := update_writeBits_range (3*I+3) (3*I+2) V (vMLastNat I jx) (by omega) hO
    rw [hb] at hu
    rw [hg1, hh0]
    exact hu
  have hchan : c_eval
      (Com.useq
        (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (Com.useq (Com.embedU (BaseUCom.H (3*I+2)))
          (Com.useq (Com.meas (3*I+2) (Com.embedU (BaseUCom.X CB)) Com.cskip)
            (Com.meas CB
              (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
                (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
                    (3*I) (3*I+1) (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                  (Com.useq (Com.embedU (BaseUCom.X (3*I+1)))
                            (Com.embedU (BaseUCom.X (3*I+2))))))
              Com.cskip))) : BaseCom dim) (pureOf dim g0)
      = ((1 : ℂ)/2) • pureOf dim (update h0 CB true) + ((1 : ℂ)/2) • pureOf dim h0 := by
    show c_eval _ (c_eval (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)) : BaseCom dim)
      (pureOf dim g0)) = _
    rw [hcx, hmix, hclear]
  -- ⚠ the residual `underBinders … []` is DEFINITIONALLY the body but `rw` cannot see through it.
  show satisfiesWriter maDefs (F+6) cc dim _ _
  rw [hin, hchan]
  have hcells : ∀ p ∈ writerCells maDefs (F+6) cc
      (Writer.ketE (SExpr.app "vMLast" [SExpr.var "i", SExpr.var "x"])
        (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)))),
      p.1 < 3*I+3 ∧ p.2 = Nat.testBit (vMLastNat I jx) p.1 :=
    writerCells_range_mem maDefs (F+6) cc _ _ (3*I+3) (vMLastNat I jx) (hN (F+6)) hvalue
  refine satisfiesWriter_of_support maDefs (F+6) cc dim _ _ ?_ ?_
  · -- Hermiticity: each leg is an outer product and `1/2` is real
    simp [pureOf, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  · -- one-sided support, leg by leg.  ★ the `cb`-leg agrees BECAUSE `p.1 < 3*i+3 ≤ cb`.
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        writer_proj_support maDefs (F+6) cc dim _ rfl (update h0 CB true) (by
          intro p hp
          obtain ⟨hlt, hval⟩ := hcells p hp
          refine ⟨by omega, ?_⟩
          simp only [update]
          rw [if_neg (by omega : ¬ (p.1 = CB)), hh0, writeBits_range, if_pos hlt]
          exact hval.symm),
        writer_proj_support maDefs (F+6) cc dim _ rfl h0 (by
          intro p hp
          obtain ⟨hlt, hval⟩ := hcells p hp
          refine ⟨by omega, ?_⟩
          rw [hh0, writeBits_range, if_pos hlt]
          exact hval.symm)]

/-! ### §13g ★★★★★★ THE TWO HALVES MEET -/

theorem gidneyMeasLastRev_meets_its_spec (F : Nat) (c : Ctx) (dim J CB : Nat)
    (hIc : c.lookupVar "i" = ((J+1 : Nat) : ℂ))
    (hdim : 3*(J+1)+3 ≤ dim) (hcbd : CB + 1 ≤ dim) (hcb : 3*(J+1)+3 ≤ CB)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("i", J+1), ("cb", CB)]
            (Circ.call "gidneyMeasLastRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)).toBaseCom
              [] dim [("i", J+1), ("cb", CB)] 0 = some C) :
    specTriple maGidneyMeasLastRevReq maDefs (F+6) c dim C := by
  rw [gidneyMeasLastRev_lower] at hC
  simp only [Nat.zero_add] at hC
  cases hC
  exact gidneyMeasLastRev_correct F c dim (J+1) CB hIc (by omega) hdim hcbd hcb

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `1 ≤ i`, `3*i+3 ≤ dim`, `cb+1 ≤ dim`, `3*i+3 ≤ cb`, the
    `Ctx` binding for `i` and `hC` are ALL discharged together at a CONCRETE point, and `hC` is
    SUPPLIED by the corpus's own lowering rather than assumed — so no circuit hypothesis and no
    context hypothesis survives.  `i = 1`, `cb = 6`, `dim = 7`. -/
theorem gidneyMeasLastRev_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 7,
      (FormalRV.QParam.elabAt maGadgets [] 8 [("i", 0+1), ("cb", 6)]
          (Circ.call "gidneyMeasLastRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)).toBaseCom
            [] 7 [("i", 0+1), ("cb", 6)] 0 = some C
      ∧ specTriple maGidneyMeasLastRevReq maDefs (F+6)
          { vars := [("i", ((1 : Nat) : ℂ))] } 7 C :=
  ⟨_, gidneyMeasLastRev_lower 7 0 0 6,
    gidneyMeasLastRev_meets_its_spec F { vars := [("i", ((1 : Nat) : ℂ))] } 7 0 6
      rfl (by omega) (by omega) (by omega) _ (gidneyMeasLastRev_lower 7 0 0 6)⟩

/-- ⚠⚠ **AND THE WITNESS IS NOT AT A DEGENERATE PARAMETER.**  A witness whose loop range is empty
    or whose cell aliases itself proves nothing; each clause below rules one of those out.

  * `i = 1` is the SMALLEST value `requires 1 ≤ i` admits, and it is exactly where the prefix
    `CX(3*(i-1)+2, 3*i+2)` stops being a SELF-LOOP: at `i = 0` the monus makes control `= 2 =`
    target and `c_eval_cx_basis`'s `c ≠ t` is unavailable.  At `i = 1` it is `CX(2,5)` — two
    distinct wires, BOTH inside the band `q[0,6)`, so the prefix really runs.
  * `cb = 6` is the SMALLEST slot `requires 3*i+3 ≤ cb` admits — the first slot strictly above the
    data band — and it is DISTINCT from the measured wire `5`, which is `mxInto_chan_mixture`'s
    `j ≠ s`.  `dim = 7` is then the smallest width carrying both `3*i+3 ≤ dim` and `cb+1 ≤ dim`.
  * `vMLast` MOVES the value there: `32 ↦ 0` (the release clears wire 5) and `36 ↦ 4` (the prefix
    CX fires AND the release clears).  A parameter where `vMLast` were the identity would exercise
    neither cell — `4 ↦ 4` is that case, and it is a fixed point only because the two cells CANCEL
    on wire 5, which is itself evidence that both ran. -/
theorem gidneyMeasLastRev_witness_is_not_degenerate :
    (3*(1-1)+2 : Nat) ≠ 3*1+2
    ∧ (3*1+3 : Nat) ≤ 6 ∧ (6 : Nat) + 1 ≤ 7 ∧ (3*1+3 : Nat) ≤ 7 ∧ (6 : Nat) ≠ 3*1+2
    ∧ vMLastNat 1 32 = 0 ∧ vMLastNat 1 36 = 4 ∧ vMLastNat 1 4 = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    · show relNat _ (cxNat _ _ _) = _
      decide

/-- ⚠ **THE RELEASE IS LOAD-BEARING IN THE `ensures`, NOT DECORATION.**  A proof that stopped after
    the prefix `CX` would be about `cxNat`, and `cxNat` DISAGREES with `vMLast` on the released
    wire — so it would not meet this block's cells. -/
theorem gidneyMeasLastRev_release_is_load_bearing :
    Nat.testBit (vMLastNat 1 4) 5 ≠ Nat.testBit (cxNat 2 5 4) 5 := by decide


/-- ⚠⚠ **THE `requires` THIS ROW LEANS ON, PINNED TO THE PARSE.**  `hcb : 3*i+3 ≤ cb` is not an
    assumption the row invented: `6605c469` put the record-band separation into the `.prog` and the
    fourth conjunct below IS it.  ★ A `rfl`, so it goes RED if the conjunct is ever dropped — which
    matters because `specTriple` does not read `requires` at all, so nothing else in this file
    would notice (`the-obligation-must-BE-the-parse-not-a-lean-def`). -/
theorem gidneyMeasLastRev_requires_pinned : maGidneyMeasLastRevReq.requires
    = (SProp'.cmp CmpOp.le (SExpr.lit 1) (SExpr.var "i")).and
        ((SProp'.cmp CmpOp.le
            (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 3))
            (SExpr.var "dim")).and
          ((SProp'.cmp CmpOp.le
              (SExpr.add (SExpr.var "cb") (SExpr.lit 1)) (SExpr.var "dim")).and
            (SProp'.cmp CmpOp.le
              (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 3))
              (SExpr.var "cb")))) := rfl

/-! ## §14 ★★★★★★ `gidneyMeasInteriorRev` — THE **INTERIOR** RELEASE CELL

```
gadget gidneyMeasInteriorRev[q: 3*i+5, c: cb+1](i, cb):
  CX(3*i+2, 3*(i+1)+1)
  CX(3*i+2, 3*(i+1))
  CX(3*(i-1)+2, 3*i+2)
  H(3*i+2)
  measure 3*i+2 ↦ c[cb]
  when c[cb]: X(3*i+1); CZ(3*i, 3*i+1); X(3*i+1); X(3*i+2)
ensures {{ |vMInt(i, x)⟩_q[0, 3*i+5) }}
```

★ §13 is this gadget's LAST-cell sibling: one prefix `CX` there, THREE here, and the same release
tail.  ⚠ The two rows do NOT share a proof shape, and that is deliberate — §13 evaluates the
release to an explicit two-term mixture (`mxInto_chan_mixture`) and then supports each leg, while
this one never names the mixture at all: it transports a per-wire READING through the whole tail
(§14c) and hands §12b one support fact per wire of the band.  The second route is the one that
scales to a band whose width is symbolic, which is why it is here and not there.

★ `1 ≤ i` is the block's `requires`, and it is what stops `3*(i-1)+2` from collapsing onto its own
target by MONUS — at `i = 0` the third prefix gate would be the self-loop `CX(2,2)`
(`gidney-adder-n1-emits-cx-self-loop`). -/

/-! ### §14a THE PARSED SHAPES, PINNED -/

theorem mIntRev_binders : maGidneyMeasInteriorRevReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5))))] := rfl

theorem mIntRev_assumes : maGidneyMeasInteriorRevReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)))) } := rfl

theorem mIntRev_ensures : maGidneyMeasInteriorRevReq.ensures
    = some { ket := .w (.ketE (.app "vMInt" [.var "i", .var "x"])
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)))) } := rfl

/-! ### §14b THE `define` TABLE — `vMInt`, READ

⚠ `vMInt` is the `define` no shipped row had needed before this one; `relV` is read once in §12a,
and the other four (`bit`/`flip`/`xorInto`/`cxV`) are already read by §5 and reused verbatim. -/

abbrev vMIntBody : SExpr :=
  SExpr.app "relV"
    [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
     SExpr.app "cxV"
       [SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2),
        SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
        SExpr.app "cxV"
          [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
           SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1)),
           SExpr.app "cxV"
             [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
              SExpr.add (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) (.lit 1),
              .var "x"]]]]

theorem vMInt_lookup : maDefs.find? (fun p => p.1 == "vMInt")
    = some ("vMInt", { params := ["i","x"], body := vMIntBody }) := rfl

/-- the Nat reading of the file's `vMInt` — pinned to the parse by `ma_vMInt_value`. -/
def vMIntNat (I x : Nat) : Nat :=
  relNat (3*I+2)
    (cxNat (3*(I-1)+2) (3*I+2)
      (cxNat (3*I+2) (3*(I+1))
        (cxNat (3*I+2) (3*(I+1)+1) x)))

theorem ma_vMInt_unfold (F : Nat) (c : Ctx) (I X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vMInt" [I, X])
      = SExpr.evalF maDefs F
          { c with vars := [("i", SExpr.evalF maDefs F c I),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vMIntBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vMInt_lookup]
  rfl

/-- ★★★★★ `vMInt` IS the body of `gidneyMeasInteriorRev`, as arithmetic — the three prefix `CX`s
    and then the release of the carry wire.  Eight `.app` levels deep, exactly like `vInt`. -/
theorem ma_vMInt_value (F : Nat) (c : Ctx) (Ie Xe : SExpr) (I x : Nat)
    (hI : SExpr.evalF maDefs (F+7) c Ie = (I : ℂ))
    (hx : SExpr.evalF maDefs (F+7) c Xe = (x : ℂ))
    (hI1 : 1 ≤ I) :
    SExpr.evalF maDefs (F+8) c (SExpr.app "vMInt" [Ie, Xe]) = ((vMIntNat I x : Nat) : ℂ) := by
  rw [ma_vMInt_unfold (F+7) c Ie Xe, hI, hx]
  set c' : Ctx := { c with vars := [("i", (I:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvi : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have e3i : ∀ f, SExpr.evalF maDefs f c' (SExpr.mul (.lit 3) (.var "i")) = ((3*I : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 3 I (valN_lit _ _ _ _) (hvi f)
  have eA : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2)) = ((3*I+2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*I) 2 (e3i f) (valN_lit _ _ _ _)
  have ei1 : ∀ f, SExpr.evalF maDefs f c' (SExpr.add (.var "i") (.lit 1)) = ((I+1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ I 1 (hvi f) (valN_lit _ _ _ _)
  have eB' : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) = ((3*(I+1) : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 3 (I+1) (valN_lit _ _ _ _) (ei1 f)
  have eB : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) (.lit 1))
      = ((3*(I+1)+1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*(I+1)) 1 (eB' f) (valN_lit _ _ _ _)
  have ei_1 : ∀ f, SExpr.evalF maDefs f c' (SExpr.sub (.var "i") (.lit 1)) = ((I-1 : Nat) : ℂ) :=
    fun f => valN_sub _ _ _ _ _ I 1 (hvi f) (valN_lit _ _ _ _) hI1
  have eC : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2))
      = ((3*(I-1)+2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*(I-1)) 2
      (valN_mul _ _ _ _ _ 3 (I-1) (valN_lit _ _ _ _) (ei_1 f)) (valN_lit _ _ _ _)
  -- innermost first: three `cxV`s, then the `relV`
  have h1 := ma_cxV_value F c' _ _ _ (3*I+2) (3*(I+1)+1) x
    (eA (F+3)) (eB (F+3)) (hvx (F+3))
  have h2 := ma_cxV_value (F+1) c' _ _ _ (3*I+2) (3*(I+1))
    (cxNat (3*I+2) (3*(I+1)+1) x) (eA (F+4)) (eB' (F+4)) h1
  have h3 := ma_cxV_value (F+2) c' _ _ _ (3*(I-1)+2) (3*I+2)
    (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) x)) (eC (F+5)) (eA (F+5)) h2
  exact ma_relV_value (F+5) c' _ _ (3*I+2) _ (eA (F+6)) h3

/-! ### §14c ★★★★★ THE READING CALCULUS — `proj w dim v * σ = σ`, TRANSPORTED

★ `Grover.ZeroAt` is this at `v = false` and `MeasAdderAncilla.OneAt` at `v = true`; the row needs
it at an ARBITRARY bit, on every wire of a `3*i+5`-wide band, so it is stated once over `v`. -/

/-- a gate that does not touch `w` carries the reading. -/
theorem rd_embedU_fresh (dim w : Nat) (v : Bool) (u : BaseUCom dim)
    (hfr : BaseUCom.is_fresh w u) (ρ : DensityMat dim)
    (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim v * c_eval (Com.embedU u) ρ = c_eval (Com.embedU u) ρ :=
  MeasAdderAncilla.projAt_conj_comm dim w v (uc_eval u)
    (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh w u hfr _) ρ h

/-- ★★★ **`proj w` COMMUTES WITH A `controlled_Rz` AT *EVERY* WIRE, INCLUDING ITS TARGET.**
    ⚠ `Grover.proj_comm_controlled_Rz` carries `q ≠ ct` and therefore cannot see the target wire —
    which is the one this gadget's `CZ(3*i, 3*i+1)` fixup needs.  Both matrices are DIAGONAL in the
    computational basis (each scales `f_to_vec f` by a scalar), and scalars commute. -/
theorem rd_proj_comm_crz (dim w cq ct : Nat) (hw : w < dim) (hcq : cq < dim) (hct : ct < dim)
    (hne : cq ≠ ct) (v : Bool) (lam : ℝ) :
    BaseUCom.proj w dim v * uc_eval (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)
      = uc_eval (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim) * BaseUCom.proj w dim v := by
  have hid : (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)
      = FormalRV.SQIRPort.controlled_Rz cq ct lam := rfl
  rw [hid]
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.mul_assoc,
      FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim cq ct hcq hct hne lam f,
      Matrix.mul_smul, f_to_vec_proj dim w hw v f,
      Matrix.mul_assoc, f_to_vec_proj dim w hw v f,
      Matrix.mul_smul,
      FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim cq ct hcq hct hne lam f,
      smul_smul, smul_smul, mul_comm]

theorem rd_crz (dim w cq ct : Nat) (hw : w < dim) (hcq : cq < dim) (hct : ct < dim)
    (hne : cq ≠ ct) (v : Bool) (lam : ℝ) (ρ : DensityMat dim)
    (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim v
        * c_eval (Com.embedU (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)) ρ
      = c_eval (Com.embedU (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)) ρ :=
  MeasAdderAncilla.projAt_conj_comm dim w v _
    (rd_proj_comm_crz dim w cq ct hw hcq hct hne v lam) ρ h

/-- `X` at the wire itself FLIPS the reading. -/
theorem rd_X_self (dim w : Nat) (v : Bool) (ρ : DensityMat dim)
    (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim (!v) * c_eval (Com.embedU (BaseUCom.X w) : BaseCom dim) ρ
      = c_eval (Com.embedU (BaseUCom.X w) : BaseCom dim) ρ := by
  have hs : BaseUCom.proj w dim (!v) * uc_eval (BaseUCom.X w : BaseUCom dim)
      = uc_eval (BaseUCom.X w : BaseUCom dim) * BaseUCom.proj w dim v := by
    have hx := MeasAdderAncilla.proj_X_swap dim w (!v)
    rwa [Bool.not_not] at hx
  show BaseUCom.proj w dim (!v) * (uc_eval (BaseUCom.X w : BaseUCom dim) * ρ
      * (uc_eval (BaseUCom.X w : BaseUCom dim))ᴴ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hs,
      Matrix.mul_assoc (uc_eval (BaseUCom.X w : BaseUCom dim)) (BaseUCom.proj w dim v) ρ, h]
  rfl

/-- a measurement at ANOTHER wire carries the reading, provided both branches do. -/
theorem rd_meas_other (dim w r : Nat) (v : Bool) (c1 c0 : BaseCom dim) (hwr : w ≠ r)
    (h1 : ∀ σ : DensityMat dim,
      BaseUCom.proj w dim v * σ = σ → BaseUCom.proj w dim v * c_eval c1 σ = c_eval c1 σ)
    (h0 : ∀ σ : DensityMat dim,
      BaseUCom.proj w dim v * σ = σ → BaseUCom.proj w dim v * c_eval c0 σ = c_eval c0 σ)
    (ρ : DensityMat dim) (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim v * c_eval (Com.meas r c1 c0) ρ = c_eval (Com.meas r c1 c0) ρ := by
  show BaseUCom.proj w dim v
      * (c_eval c1 (BaseUCom.proj r dim true * ρ * (BaseUCom.proj r dim true)ᴴ)
          + c_eval c0 (BaseUCom.proj r dim false * ρ * (BaseUCom.proj r dim false)ᴴ)) = _
  rw [Matrix.mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact h1 _ (MeasAdderAncilla.projAt_conj_proj dim w r v true hwr ρ h)
  · exact h0 _ (MeasAdderAncilla.projAt_conj_proj dim w r v false hwr ρ h)

/-! ### §14d THE GADGET'S TWO HALVES, AS `BaseCom`s -/

/-- the fixup the record slot drives — `X(3i+1); CZ(3i,3i+1); X(3i+1); X(3i+2)`, lowered.
    ⚠ `CZ` is `.ctrl a (.Rz b 0)`, so it lowers to the FIVE-GATE `controlled_Rz` sandwich; there is
    no `Z` in `BaseUCom` and no `Gate` arm for it. -/
noncomputable def fixCom (dim Q0 Q1 A : Nat) (lam : ℝ) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X Q1))
    (Com.useq (Com.embedU (BaseUCom.controlled_Rz Q0 Q1 lam))
      (Com.useq (Com.embedU (BaseUCom.X Q1)) (Com.embedU (BaseUCom.X A))))

/-- the release tail — `H(qc); measure qc ↦ c[sl]; when c[sl]: fixup`. -/
noncomputable def relCom (dim Q0 Q1 A CB : Nat) (lam : ℝ) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H A))
    (Com.useq (Com.meas A (Com.embedU (BaseUCom.X CB)) Com.cskip)
      (Com.meas CB (fixCom dim Q0 Q1 A lam) Com.cskip))

/-- ★★★★★ **THE FIXUP IS THE IDENTITY ON EVERY READING OFF THE CARRY WIRE.**
    The `X(Q1) … X(Q1)` pair flips the reading and flips it back, and the `CZ` between them is
    DIAGONAL, so it never disturbs either — which is exactly why the corpus can write the fixup as
    a phase correction and still claim a basis `ensures`. -/
theorem rd_fix (dim Q0 Q1 A w : Nat) (v : Bool) (lam : ℝ)
    (hw : w < dim) (hQ0 : Q0 < dim) (hQ1 : Q1 < dim) (hQ01 : Q0 ≠ Q1) (hwA : w ≠ A)
    (ρ : DensityMat dim) (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim v * c_eval (fixCom dim Q0 Q1 A lam) ρ
      = c_eval (fixCom dim Q0 Q1 A lam) ρ := by
  show BaseUCom.proj w dim v
      * c_eval (Com.embedU (BaseUCom.X A))
          (c_eval (Com.embedU (BaseUCom.X Q1))
            (c_eval (Com.embedU (BaseUCom.controlled_Rz Q0 Q1 lam))
              (c_eval (Com.embedU (BaseUCom.X Q1)) ρ))) = _
  refine rd_embedU_fresh dim w v (BaseUCom.X A) hwA _ ?_
  by_cases hwQ1 : w = Q1
  · subst hwQ1
    have h1 := rd_X_self dim w v ρ h
    have h2 := rd_crz dim w Q0 w hw hQ0 hw hQ01 (!v) lam _ h1
    have h3 := rd_X_self dim w (!v) _ h2
    rwa [Bool.not_not] at h3
  · have h1 := rd_embedU_fresh dim w v (BaseUCom.X Q1) hwQ1 ρ h
    have h2 := rd_crz dim w Q0 Q1 hw hQ0 hQ1 hQ01 v lam _ h1
    exact rd_embedU_fresh dim w v (BaseUCom.X Q1) hwQ1 _ h2

/-- ★★★★★ …and so is the whole release tail, at every wire other than the carry and the slot. -/
theorem rd_rel (dim Q0 Q1 A CB w : Nat) (v : Bool) (lam : ℝ)
    (hw : w < dim) (hQ0 : Q0 < dim) (hQ1 : Q1 < dim) (hQ01 : Q0 ≠ Q1)
    (hwA : w ≠ A) (hwCB : w ≠ CB)
    (ρ : DensityMat dim) (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim v * c_eval (relCom dim Q0 Q1 A CB lam) ρ
      = c_eval (relCom dim Q0 Q1 A CB lam) ρ := by
  show BaseUCom.proj w dim v
      * c_eval (Com.meas CB (fixCom dim Q0 Q1 A lam) Com.cskip)
          (c_eval (Com.meas A (Com.embedU (BaseUCom.X CB)) Com.cskip)
            (c_eval (Com.embedU (BaseUCom.H A)) ρ)) = _
  have h0 := rd_embedU_fresh dim w v (BaseUCom.H A) hwA ρ h
  have h1 := rd_meas_other dim w A v (Com.embedU (BaseUCom.X CB)) Com.cskip hwA
    (fun σ hσ => rd_embedU_fresh dim w v (BaseUCom.X CB) hwCB σ hσ)
    (fun _ hσ => hσ) _ h0
  exact rd_meas_other dim w CB v (fixCom dim Q0 Q1 A lam) Com.cskip hwCB
    (fun σ hσ => rd_fix dim Q0 Q1 A w v lam hw hQ0 hQ1 hQ01 hwA σ hσ)
    (fun _ hσ => hσ) _ h1

/-- ★★★★★★ **THE CARRY WIRE IS RELEASED.**  `MeasAdderAncilla.zeroAt_release_cell` verbatim; the
    only thing this row owes is that THIS fixup clears a `|1⟩` carry, which is `X(A)` at the end
    with three carry-fresh gates before it. -/
theorem rd_rel_carry (dim Q0 Q1 A CB : Nat) (lam : ℝ)
    (hA : A < dim) (hQ0 : Q0 < dim) (hQ1 : Q1 < dim) (hQ01 : Q0 ≠ Q1)
    (hAQ1 : A ≠ Q1) (hACB : A ≠ CB)
    (ρ : DensityMat dim) (hρ : ZeroAt dim CB ρ) :
    ZeroAt dim A (c_eval (relCom dim Q0 Q1 A CB lam) ρ) := by
  have hF : ∀ σ : DensityMat dim, OneAt dim A σ →
      ZeroAt dim A (c_eval (fixCom dim Q0 Q1 A lam) σ) := by
    intro σ hσ
    have h1 : OneAt dim A (c_eval (Com.embedU (BaseUCom.X Q1) : BaseCom dim) σ) :=
      MeasAdderAncilla.oneAt_embedU_fresh dim A (BaseUCom.X Q1) hAQ1 σ hσ
    have h2 : OneAt dim A
        (c_eval (Com.embedU (BaseUCom.controlled_Rz Q0 Q1 lam) : BaseCom dim) _) :=
      rd_crz dim A Q0 Q1 hA hQ0 hQ1 hQ01 true lam _ h1
    exact MeasAdderAncilla.zeroAt_X_of_oneAt dim A _
      (MeasAdderAncilla.oneAt_embedU_fresh dim A (BaseUCom.X Q1) hAQ1 _ h2)
  exact MeasAdderAncilla.zeroAt_release_cell dim A CB hACB _ hF
    (c_eval (Com.embedU (BaseUCom.H A) : BaseCom dim) ρ)
    (FormalRV.QParamSpec.Grover.zeroAt_embedU_fresh dim CB (BaseUCom.H A)
      (Ne.symm hACB) ρ hρ)

/-! ### §14e the ensures band, as a SUPPORT obligation -/

/-- the `ketE` counterpart of `satisfiesWriter_ketConst_of_support` — a `|e⟩` band supports as soon
    as every one of its cells does.  ⚠ `writer_proj_support` states this only at `pureOf`, and the
    output of a MEASURING gadget is not a `pureOf`. -/
theorem writer_ketE_support (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (e : SExpr) (band : Band) (σ : DensityMat dim)
    (hcell : ∀ p ∈ writerCells de fuel c (Writer.ketE e band),
      BaseUCom.proj p.1 dim p.2 * σ = σ) :
    Writer.proj de fuel c dim (Writer.ketE e band) * σ = σ := by
  rw [writer_ketE_is_padBand]
  refine padBand_support dim _ _ _ (fun p hp => ?_)
  exact hcell (p.1, Nat.testBit (toN (SExpr.evalF de fuel c e)) p.2)
    (by simp only [writerCells, List.mem_map]; exact ⟨p, hp, rfl⟩)

/-! ### §14f THE CELL VALUES -/

/-- the three prefix `CX`s, as arithmetic. -/
def vM3 (I x : Nat) : Nat :=
  cxNat (3*(I-1)+2) (3*I+2) (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) x))

theorem vMIntNat_eq (I x : Nat) : vMIntNat I x = relNat (3*I+2) (vM3 I x) := rfl

theorem vMIntNat_bit_carry (I x : Nat) : Nat.testBit (vMIntNat I x) (3*I+2) = false := by
  rw [vMIntNat_eq, testBit_relNat, if_pos rfl]

theorem vMIntNat_bit_off (I x j : Nat) (hj : j ≠ 3*I+2) :
    Nat.testBit (vMIntNat I x) j = Nat.testBit (vM3 I x) j := by
  rw [vMIntNat_eq, testBit_relNat, if_neg hj]

/-! ### §14g ★★★ THE LOWERING, PINNED BY `rfl` -/

theorem mIntRev_lower (dim off I CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("i", I), ("cb", CB)]
        (Circ.call "gidneyMeasInteriorRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("i", I), ("cb", CB)] off
      = some
        (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)+1))))
         (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)))))
          (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*(I-1)+2)) (off+(3*I+2))))
           (relCom dim (off+(3*I)) (off+(3*I+1)) (off+(3*I+2)) CB
             (-(Real.pi / (2:ℝ)^(0:ℕ))))))) := rfl

/-! ### §14h ★★★★★★ THE ROW -/

set_option maxHeartbeats 1000000 in
theorem gidneyMeasInteriorRev_correct (F : Nat) (c : Ctx) (dim I CB : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I) (hdim : 3*I+5 ≤ dim)
    (hCB : 3*I+5 ≤ CB) (hCBd : CB < dim) :
    specTriple maGidneyMeasInteriorRevReq maDefs (F+8) c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
       (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
        (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
         (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:ℕ))))))) := by
  refine specTriple_of_basis_support maGidneyMeasInteriorRevReq maDefs (F+8) c dim _ _ _
    mIntRev_assumes mIntRev_ensures rfl ?_
  rw [mIntRev_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  -- `i` and `cb` are GADGET PARAMETERS, not spec binders: they survive `withVar "x"`.
  have hli : cc.lookupVar "i" = (I : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hIc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvi : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ hli
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hN : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)) = ((3*I+5 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ (3*I) 5
      (valN_mul _ _ _ _ _ 3 I (valN_lit _ _ _ _) (hvi f)) (valN_lit _ _ _ _)
  have hVe := ma_vMInt_value F cc (SExpr.var "i") (SExpr.var "x") I jx
    (hvi (F+7)) (hvx (F+7)) hI1
  have hin : basisOf maDefs (F+8) cc
      (Writer.ketE (SExpr.var "x")
        (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5))))
      (fun _ => false) = writeBits (List.range (3*I+5)) jx (fun _ => false) := by
    simp only [basisOf, wires_range_zero maDefs (F+8) cc _ (3*I+5) (hN (F+8)),
               valN_toN (hvx (F+8))]
  -- ⚠ the residual `underBinders … []` is DEFINITIONALLY the body but `rw` cannot see through it.
  show Writer.proj maDefs (F+8) cc dim
      (Writer.ketE (SExpr.app "vMInt" [SExpr.var "i", SExpr.var "x"])
        (Band.range Space.q (SExpr.lit 0)
          (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 5))))
      * c_eval _ (pureOf dim (basisOf maDefs (F+8) cc
          (Writer.ketE (SExpr.var "x")
            (Band.range Space.q (SExpr.lit 0)
              (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 5))))
          (fun _ => false)))
        = c_eval _ (pureOf dim (basisOf maDefs (F+8) cc
          (Writer.ketE (SExpr.var "x")
            (Band.range Space.q (SExpr.lit 0)
              (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 5))))
          (fun _ => false)))
  rw [hin]
  -- the three prefix `CX`s relabel the band write to `vM3`
  have s1 : update (writeBits (List.range (3*I+5)) jx (fun _ => false)) (3*(I+1)+1)
        (xor (writeBits (List.range (3*I+5)) jx (fun _ => false) (3*(I+1)+1))
             (writeBits (List.range (3*I+5)) jx (fun _ => false) (3*I+2)))
      = writeBits (List.range (3*I+5)) (cxNat (3*I+2) (3*(I+1)+1) jx) (fun _ => false) :=
    cxAct_band (3*I+5) (3*I+2) (3*(I+1)+1) jx (by omega) (by omega)
  have s2 : update (writeBits (List.range (3*I+5)) (cxNat (3*I+2) (3*(I+1)+1) jx)
          (fun _ => false)) (3*(I+1))
        (xor (writeBits (List.range (3*I+5)) (cxNat (3*I+2) (3*(I+1)+1) jx)
                (fun _ => false) (3*(I+1)))
             (writeBits (List.range (3*I+5)) (cxNat (3*I+2) (3*(I+1)+1) jx)
                (fun _ => false) (3*I+2)))
      = writeBits (List.range (3*I+5))
          (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) jx)) (fun _ => false) :=
    cxAct_band (3*I+5) (3*I+2) (3*(I+1)) _ (by omega) (by omega)
  have s3 : update (writeBits (List.range (3*I+5))
            (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) jx)) (fun _ => false)) (3*I+2)
        (xor (writeBits (List.range (3*I+5))
                (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) jx))
                (fun _ => false) (3*I+2))
             (writeBits (List.range (3*I+5))
                (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) jx))
                (fun _ => false) (3*(I-1)+2)))
      = writeBits (List.range (3*I+5)) (vM3 I jx) (fun _ => false) :=
    cxAct_band (3*I+5) (3*(I-1)+2) (3*I+2) _ (by omega) (by omega)
  have hchan :
      c_eval (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
       (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
        (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
         (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:ℕ)))))))
        (pureOf dim (writeBits (List.range (3*I+5)) jx (fun _ => false)))
      = c_eval (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:ℕ))))
          (pureOf dim (writeBits (List.range (3*I+5)) (vM3 I jx) (fun _ => false))) := by
    show c_eval (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:ℕ))))
        (c_eval (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
          (c_eval (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
            (c_eval (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
              (f_to_vec dim (writeBits (List.range (3*I+5)) jx (fun _ => false))
                * (f_to_vec dim (writeBits (List.range (3*I+5)) jx (fun _ => false)))ᴴ)))) = _
    rw [c_eval_cx_basis dim (3*I+2) (3*(I+1)+1) (by omega) (by omega) (by omega) _, s1,
        c_eval_cx_basis dim (3*I+2) (3*(I+1)) (by omega) (by omega) (by omega) _, s2,
        c_eval_cx_basis dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) _, s3]
    rfl
  rw [hchan]
  -- what is left is ONE support fact per wire of the `ensures` band
  refine writer_ketE_support maDefs (F+8) cc dim _ _ _ (fun p hp => ?_)
  obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F+8) cc _ _ (3*I+5) (vMIntNat I jx)
    (hN (F+8)) hVe p hp
  have hG3 : ∀ w, w < 3*I+5 →
      writeBits (List.range (3*I+5)) (vM3 I jx) (fun _ => false) w
        = Nat.testBit (vM3 I jx) w := by
    intro w hw; rw [writeBits_range, if_pos hw]
  have hslot : writeBits (List.range (3*I+5)) (vM3 I jx) (fun _ => false) CB = false := by
    rw [writeBits_range, if_neg (by omega)]
  rw [hval]
  by_cases hpA : p.1 = 3*I+2
  · -- THE CARRY WIRE — the release calculus, verbatim
    rw [hpA, vMIntNat_bit_carry]
    exact rd_rel_carry dim (3*I) (3*I+1) (3*I+2) CB _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _
      (pad_u_pureOf dim CB false _ hCBd hslot)
  · -- EVERY OTHER WIRE — the reading is carried through the whole tail
    rw [vMIntNat_bit_off I jx p.1 hpA]
    exact rd_rel dim (3*I) (3*I+1) (3*I+2) CB p.1 _ _
      (by omega) (by omega) (by omega) (by omega) hpA (by omega) _
      (pad_u_pureOf dim p.1 _ _ (by omega) (hG3 p.1 hlt))

/-- ★★★★★★ **THE TWO HALVES MEET**, parametrically — the row is about the circuit the FILE
    lowers to, not about a hand-built `Com`. -/
theorem gidneyMeasInteriorRev_meets_its_spec (F : Nat) (c : Ctx) (dim I CB : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I) (hdim : 3*I+5 ≤ dim)
    (hCB : 3*I+5 ≤ CB) (hCBd : CB < dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("i", I), ("cb", CB)]
            (Circ.call "gidneyMeasInteriorRev" [GExpr.var "i", GExpr.var "cb"]
              MapExpr.idM)).toBaseCom [] dim [("i", I), ("cb", CB)] 0 = some C) :
    specTriple maGidneyMeasInteriorRevReq maDefs (F+8) c dim C := by
  rw [mIntRev_lower] at hC
  cases hC
  simpa using gidneyMeasInteriorRev_correct F c dim I CB hIc hI1 hdim hCB hCBd

/-! ### §14i ⚠⚠ ANTI-VACUITY — THE WITNESS, AND WHY `i = 1` IS NOT DEGENERATE

★ `i = 1` is the SMALLEST parameter the block admits (`requires 1 ≤ i`) and it already exercises a
REAL cell: the gadget's six wires are `3*(i-1)+2, 3*i, 3*i+1, 3*i+2, 3*(i+1), 3*(i+1)+1`, which at
`i = 1` are `2, 3, 4, 5, 6, 7` — PAIRWISE DISTINCT.  So all three prefix `CX`s move a bit between
two different wires, the `CZ` has distinct control and target, and the carry wire `5` is genuinely
written by `CX(2,5)` before it is measured.
⚠ At `i = 0` — which the `requires` forbids — `3*(i-1)+2` is MONUS and evaluates to `2`, aliasing
the carry wire with its own control and emitting a self-loop `CX(2,2)`
(`gidney-adder-n1-emits-cx-self-loop`).  That is the degeneracy this witness must avoid, and `1 ≤ i`
is exactly what rules it out.
⚠ `cb = 8` and `dim = 9` are likewise the SMALLEST admissible: `cb` must clear the `3*i+5 = 8`-wide
band (§14j) and `cb + 1 ≤ dim`. -/

/-- ⚠ the six wires at `i = 1` really are six DIFFERENT wires — no aliasing, no self-loop. -/
theorem mIntRev_witness_wires_distinct :
    [3*(1-1)+2, 3*1, 3*1+1, 3*1+2, 3*(1+1), 3*(1+1)+1] = [2,3,4,5,6,7]
    ∧ ([2,3,4,5,6,7] : List Nat).Nodup := by
  refine ⟨rfl, by decide⟩

/-- ⚠ …and the cell is not the identity on values: bit `5` is set on input and CLEARED on output,
    and the two `CX` targets `6`,`7` really receive it.  `32 = 2^5`, `192 = 2^6 + 2^7`. -/
theorem mIntRev_witness_cell_acts : vMIntNat 1 32 = 192 := by decide

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at `i = 1`, `cb = 8`, `dim = 9` — and the lowering is
    SUPPLIED by `mIntRev_lower` rather than assumed, so the row is a theorem about the circuit the
    file really parses to. -/
theorem gidneyMeasInteriorRev_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 9,
      (FormalRV.QParam.elabAt maGadgets [] 8 [("i", 1), ("cb", 8)]
          (Circ.call "gidneyMeasInteriorRev" [GExpr.var "i", GExpr.var "cb"]
            MapExpr.idM)).toBaseCom [] 9 [("i", 1), ("cb", 8)] 0 = some C
      ∧ specTriple maGidneyMeasInteriorRevReq maDefs (F+8)
          { vars := [("i", ((1 : Nat) : ℂ))] } 9 C := by
  refine ⟨_, mIntRev_lower 9 0 1 8, ?_⟩
  refine gidneyMeasInteriorRev_meets_its_spec F { vars := [("i", ((1 : Nat) : ℂ))] } 9 1 8
    (by simp [Ctx.lookupVar]) (by omega) (by omega) (by omega) (by omega) _
    (mIntRev_lower 9 0 1 8)


/-! ### §14j ⚠⚠ **THE `requires` OF THIS BLOCK — AND THE DEFECT IT USED TO CARRY**

`6605c469` added a record-band separation conjunct to the reverse-sweep blocks —
`gidneyMeasLastRev` (`3*i + 3 ≤ cb`), `gidneyMeasFirstRev` (`5 ≤ cb`), `measANDNRelease`
(`anc < s`).  **`gidneyMeasInteriorRev` was reported as having been missed**, on the strength of a
three-conjunct `requires` read out of a STALE `.olean` (`prog-edit-does-not-invalidate-the-olean`:
a `.prog` edit does not rebuild the module that parses it, so a row developed against an old image
reads an old `requires`).  That report is WRONG about the file as it stands, and the pin below is
how it stays refuted: the parse carries `3*i + 5 ≤ cb` as its FOURTH conjunct, and that conjunct is
EXACTLY the `hCB` hypothesis §14h assumes.

⇒ the row assumes nothing the block does not promise, so a `specSat`-level composition — which
DOES read `requires`, unlike `specTriple` — can discharge it.

★ THE PIN IS A `rfl` ON THE PARSE.  If the conjunct is ever dropped again this goes RED, which is
the only durable form the observation can take: at `cb = 3*(i+1)+1` the record write would land on
a wire the gadget's first `CX` has just written, the fixup would be selected by a DATA bit rather
than by the outcome, and both the `ensures` and the release would fail on the general input. -/

theorem mIntRev_requires_pinned : maGidneyMeasInteriorRevReq.requires
    = (SProp'.cmp CmpOp.le (SExpr.lit 1) (SExpr.var "i")).and
        ((SProp'.cmp CmpOp.le
            (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 5))
            (SExpr.var "dim")).and
          ((SProp'.cmp CmpOp.le
              (SExpr.add (SExpr.var "cb") (SExpr.lit 1)) (SExpr.var "dim")).and
            (SProp'.cmp CmpOp.le
              (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 5))
              (SExpr.var "cb")))) := rfl

/-- ⚠ …and the §14i witness point really is admitted by ALL FOUR conjuncts, read as arithmetic:
    `i = 1`, `cb = 8`, `dim = 9`.  ★ Paired with `mIntRev_requires_pinned` — which says the parsed
    `requires` IS these four comparisons — this is what makes §14i a point of the block and not a
    point outside it (`unsatisfiable-hypothesis-passes-every-gate`).  ⚠ `cb = 8` and `dim = 9` are
    the SMALLEST admissible: `cb` must clear the `3*i+5 = 8`-wide band and `cb + 1 ≤ dim`. -/
theorem mIntRev_witness_meets_the_requires :
    1 ≤ 1 ∧ 3*1+5 ≤ 9 ∧ 8+1 ≤ 9 ∧ 3*1+5 ≤ (8:Nat) := by decide

/-! ## §15 ★★★★★★ `gidneyMeasFirstRev` — THE **FIRST** RELEASE CELL, AND THE ONLY ONE AT
LITERAL WIRES

```
gadget gidneyMeasFirstRev[q: 5, c: cb+1](cb):
  CX(2, 4)
  CX(2, 3)
  H(2)
  measure 2 ↦ c[cb]
  when c[cb]: X(1); CZ(0, 1); X(1); X(2)
ensures {{ |vMFirst(x)⟩_q[0, 5) }}
```

★ The reverse-sweep counterpart of §6's `gidneyFirst`: five literal wires, no `i`, so the band can
be ENUMERATED and the row reads back cell by cell exactly as §6 does.  ⚠ What it does NOT share
with §6 is the channel — the `H(2)`/measure/feed-forward makes the output a mixture, so the row
runs on §12b's support driver and on the release calculus below, not on
`specTriple_of_basis_relabel`.

⚠ `5 ≤ cb` is the block's `requires` and it is LOAD-BEARING: `zeroAt_release_cell` needs the record
slot to start at `|0⟩`, and the `assumes` band writes `x`'s bits over wires `0..4`.  §15g CONTROL 2
exhibits the dirty slot at `cb = 2`.

⚠⚠ **THE ROW STEM MUST BE THE BLOCK NAME.**  This row was developed as `gmfr_*`;
`scripts/survey_basis_rows.py` matches a `.prog` block to its `<blockName>_correct` theorem through
an explicit ALIAS table and NOTHING ELSE, so an abbreviated stem does not inflate the ledger — it
silently DEFLATES it, and the row reads as unproved.  Spelled out, it counts. -/

/-! ### §15a `ReadsAt` — `ZeroAt`/`OneAt` at once, and its transport rules -/

def ReadsAt (dim q : Nat) (v : Bool) (ρ : DensityMat dim) : Prop := proj q dim v * ρ = ρ

theorem readsAt_embedU_comm (dim q : Nat) (v : Bool) (u : BaseUCom dim)
    (hc : proj q dim v * uc_eval u = uc_eval u * proj q dim v)
    (ρ : DensityMat dim) (h : ReadsAt dim q v ρ) :
    ReadsAt dim q v (c_eval (Com.embedU u) ρ) :=
  projAt_conj_comm dim q v (uc_eval u) hc ρ h

theorem readsAt_embedU_fresh (dim q : Nat) (v : Bool) (u : BaseUCom dim)
    (hfr : BaseUCom.is_fresh q u) (ρ : DensityMat dim) (h : ReadsAt dim q v ρ) :
    ReadsAt dim q v (c_eval (Com.embedU u) ρ) :=
  readsAt_embedU_comm dim q v u
    (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh q u hfr (BaseUCom.bool_to_matrix v)) ρ h

theorem readsAt_X_flip (dim q : Nat) (v : Bool) (ρ : DensityMat dim) (h : ReadsAt dim q v ρ) :
    ReadsAt dim q (!v) (c_eval (Com.embedU (BaseUCom.X q)) ρ) := by
  show proj q dim (!v) * (uc_eval (BaseUCom.X q : BaseUCom dim) * ρ
      * (uc_eval (BaseUCom.X q : BaseUCom dim))ᴴ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_X_swap dim q (!v), Bool.not_not,
    Matrix.mul_assoc (uc_eval (BaseUCom.X q : BaseUCom dim)) (proj q dim v) ρ, h]
  rfl

theorem readsAt_meas (dim q m : Nat) (v : Bool) (hqm : q ≠ m) (A B : BaseCom dim)
    (hA : ∀ σ : DensityMat dim, ReadsAt dim q v σ → ReadsAt dim q v (c_eval A σ))
    (hB : ∀ σ : DensityMat dim, ReadsAt dim q v σ → ReadsAt dim q v (c_eval B σ))
    (ρ : DensityMat dim) (h : ReadsAt dim q v ρ) :
    ReadsAt dim q v (c_eval (Com.meas m A B) ρ) := by
  show proj q dim v * (c_eval A (proj m dim true * ρ * (proj m dim true)ᴴ)
      + c_eval B (proj m dim false * ρ * (proj m dim false)ᴴ)) = _
  rw [Matrix.mul_add, hA _ (projAt_conj_proj dim q m v true hqm ρ h),
    hB _ (projAt_conj_proj dim q m v false hqm ρ h)]
  rfl

theorem readsAt_cskip (dim q : Nat) (v : Bool) (ρ : DensityMat dim) (h : ReadsAt dim q v ρ) :
    ReadsAt dim q v (c_eval Com.cskip ρ) := h

theorem readsAt_pureOf (dim q : Nat) (f : BasisFn) (hq : q < dim) :
    ReadsAt dim q (f q) (pureOf dim f) := by
  show proj q dim (f q) * (f_to_vec dim f * (f_to_vec dim f)ᴴ) = _
  rw [← Matrix.mul_assoc]
  show (proj q dim (f q) * f_to_vec dim f) * (f_to_vec dim f)ᴴ = _
  rw [f_to_vec_proj_eq dim q hq (f q) f rfl]
  rfl

/-- ★★★★★★ **A `controlled_Rz` IS DIAGONAL, SO IT COMMUTES WITH EVERY COMPUTATIONAL-BASIS READING
— INCLUDING AT ITS OWN CONTROL AND TARGET.**

⚠ This is the one operator fact the row needed and the tree did not have in this form.  The corpus's
`CZ(0,1)` lowers (`GateLangLower.lean:133`, the `.ctrl q (.Rz t k)` arm) to exactly
`SQIRPort.controlled_Rz 0 1 (-(π/2^0))`, and `BaseUCom.is_fresh` is FALSE at wires `0` and `1` — so
`pad_u_comm_uc_eval_of_fresh` cannot carry a reading of wire `0` or `1` past the correction.
`controlled_Rz_acts_on_basis_correct` says the gate SCALES every `f_to_vec`, and a scalar commutes
with a projector, so the commutation holds at every wire whatsoever. -/
theorem proj_comm_crz (dim w q t : Nat) (hw : w < dim) (hq : q < dim) (ht : t < dim)
    (hqt : q ≠ t) (v : Bool) (lam : ℝ) :
    proj w dim v * uc_eval (FormalRV.SQIRPort.controlled_Rz q t lam : BaseUCom dim)
      = uc_eval (FormalRV.SQIRPort.controlled_Rz q t lam : BaseUCom dim) * proj w dim v := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.mul_assoc,
    FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim q t hq ht hqt lam f,
    Matrix.mul_smul, f_to_vec_proj dim w hw v f, Matrix.mul_assoc,
    f_to_vec_proj dim w hw v f, Matrix.mul_smul,
    FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim q t hq ht hqt lam f,
    smul_comm]

/-! ### §15b the `define` this row reads — `relV` is §12a's; `vMFirst` is here -/

theorem vMFirst_lookup : maDefs.find? (fun p => p.1 == "vMFirst")
    = some ("vMFirst", { params := ["x"],
                         body := SExpr.app "relV" [.lit 2,
                                   SExpr.app "cxV" [.lit 2, .lit 3,
                                     SExpr.app "cxV" [.lit 2, .lit 4, .var "x"]]] }) := rfl

theorem ma_vMFirst_unfold (F : Nat) (c : Ctx) (X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vMFirst" [X])
      = SExpr.evalF maDefs F
          { c with vars := [("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          (SExpr.app "relV" [.lit 2,
            SExpr.app "cxV" [.lit 2, .lit 3,
              SExpr.app "cxV" [.lit 2, .lit 4, .var "x"]]]) := by
  conv_lhs => rw [SExpr.evalF]
  rw [vMFirst_lookup]
  rfl

/-- the arithmetic model of `gidneyMeasFirstRev`'s body — pinned to the parse by
    `ma_vMFirst_value`, so it is the FILE's `define`, read, and not a second model. -/
def vMFirstNat (x : Nat) : Nat := relNat 2 (cxNat 2 3 (cxNat 2 4 x))

theorem ma_vMFirst_value (F : Nat) (c : Ctx) (X : SExpr) (x : Nat)
    (hx : SExpr.evalF maDefs (F+6) c X = (x : ℂ)) :
    SExpr.evalF maDefs (F+7) c (SExpr.app "vMFirst" [X]) = ((vMFirstNat x : Nat) : ℂ) := by
  rw [ma_vMFirst_unfold (F+6) c X, hx]
  set c' : Ctx := { c with vars := [("x", (x:ℂ))] ++ c.vars } with hc'
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have h1 := ma_cxV_value F c' (.lit 2) (.lit 4) (.var "x") 2 4 x
    (valN_lit _ _ _ _) (valN_lit _ _ _ _) (hvx (F+3))
  have h2 := ma_cxV_value (F+1) c' (.lit 2) (.lit 3) _ 2 3 (cxNat 2 4 x)
    (valN_lit _ _ _ _) (valN_lit _ _ _ _) h1
  exact ma_relV_value (F+4) c' (.lit 2) _ 2 (cxNat 2 3 (cxNat 2 4 x))
    (valN_lit _ _ _ _) h2

/-! ### the five bits of `vMFirstNat` — the arithmetic side of the row.
    Circuit side is `CX(2,4); CX(2,3); H(2); measure 2; when: … X(2)`, i.e.
      wire4 ↦ b4 ⊕ b2,  wire3 ↦ b3 ⊕ b2,  wire2 ↦ 0,  wires 0/1 untouched. -/

macro "vmf_bits " v:ident : tactic =>
  `(tactic|
    (simp only [vMFirstNat, testBit_relNat, testBit_cxNat]
     generalize Nat.testBit $v 0 = b0
     generalize Nat.testBit $v 1 = b1
     generalize Nat.testBit $v 2 = b2
     generalize Nat.testBit $v 3 = b3
     generalize Nat.testBit $v 4 = b4
     revert b0 b1 b2 b3 b4
     decide))

theorem vMFirst_bit0 (x : Nat) : Nat.testBit (vMFirstNat x) 0 = Nat.testBit x 0 := by vmf_bits x
theorem vMFirst_bit1 (x : Nat) : Nat.testBit (vMFirstNat x) 1 = Nat.testBit x 1 := by vmf_bits x
theorem vMFirst_bit2 (x : Nat) : Nat.testBit (vMFirstNat x) 2 = false := by vmf_bits x
theorem vMFirst_bit3 (x : Nat) :
    Nat.testBit (vMFirstNat x) 3 = (Nat.testBit x 3 ^^ Nat.testBit x 2) := by vmf_bits x
theorem vMFirst_bit4 (x : Nat) :
    Nat.testBit (vMFirstNat x) 4 = (Nat.testBit x 4 ^^ Nat.testBit x 2) := by vmf_bits x

/-! ### §15c the pins of the block, and the LOWERING -/

theorem gidneyMeasFirstRev_binders : maGidneyMeasFirstRevReq.binders
    = [("x", some (SExpr.pow (.lit 2) (.lit 5)))] := rfl

theorem gidneyMeasFirstRev_assumes : maGidneyMeasFirstRevReq.assumes
    = some { ket := .w (.ketE (.var "x") (.range .q (.lit 0) (.lit 5))) } := rfl

theorem gidneyMeasFirstRev_ensures : maGidneyMeasFirstRevReq.ensures
    = some { ket := .w (.ketE (.app "vMFirst" [.var "x"]) (.range .q (.lit 0) (.lit 5))) } := rfl

/-- the `when c[cb]:` body, EXACTLY as the lowering emits it. -/
noncomputable abbrev gmfrFix (dim : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X 1))
    (Com.useq (Com.embedU (FormalRV.SQIRPort.controlled_Rz 0 1 (-(Real.pi / (2:ℝ)^(0:Nat)))))
      (Com.useq (Com.embedU (BaseUCom.X 1)) (Com.embedU (BaseUCom.X 2))))

/-- the whole gadget at `off = 0`, record slot `CB`. -/
noncomputable abbrev gmfrCom (dim CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT 2 4))
    (Com.useq (Com.embedU (BaseUCom.CNOT 2 3))
      (Com.useq (Com.embedU (BaseUCom.H 2))
        (Com.useq (Com.meas 2 (Com.embedU (BaseUCom.X CB)) Com.cskip)
          (Com.meas CB (gmfrFix dim) Com.cskip))))

/-- ★★★ **`gidneyMeasFirstRev` LOWERS TO `gmfrCom`.**  ⚠ Note the asymmetry, which is
    `toBaseCom`'s: the QUBIT index carries `off`, the RECORD index does not
    (`GateLangLower.lean:108`), so the slot is the bare `CB`. -/
theorem gidneyMeasFirstRev_lower (dim off CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("cb", CB)]
        (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("cb", CB)] off
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+4)))
               (Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+3)))
                 (Com.useq (Com.embedU (BaseUCom.H (off+2)))
                   (Com.useq (Com.meas (off+2) (Com.embedU (BaseUCom.X CB)) Com.cskip)
                     (Com.meas CB
                       (Com.useq (Com.embedU (BaseUCom.X (off+1)))
                         (Com.useq (Com.embedU
                             (FormalRV.SQIRPort.controlled_Rz (off+0) (off+1)
                               (-(Real.pi / (2:ℝ)^(0:Nat)))))
                           (Com.useq (Com.embedU (BaseUCom.X (off+1)))
                                     (Com.embedU (BaseUCom.X (off+2))))))
                       Com.cskip))))) := rfl

theorem gidneyMeasFirstRev_lower_zero (dim CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("cb", CB)]
        (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("cb", CB)] 0
      = some (gmfrCom dim CB) := rfl

/-! ### §15d the correction body, transported -/

/-- the correction preserves a reading at any wire OTHER than `1` and `2`. -/
theorem gmfrFix_reads_off (dim w : Nat) (v : Bool) (hw : w < dim) (h0 : (0:Nat) < dim)
    (h1 : (1:Nat) < dim) (hw1 : w ≠ 1) (hw2 : w ≠ 2)
    (σ : DensityMat dim) (h : ReadsAt dim w v σ) : ReadsAt dim w v (c_eval (gmfrFix dim) σ) :=
  readsAt_embedU_fresh dim w v (BaseUCom.X 2) hw2 _
    (readsAt_embedU_fresh dim w v (BaseUCom.X 1) hw1 _
      (readsAt_embedU_comm dim w v _
          (proj_comm_crz dim w 0 1 hw h0 h1 (by omega) v _) _
        (readsAt_embedU_fresh dim w v (BaseUCom.X 1) hw1 σ h)))

/-- …and at wire `1` the two `X`s cancel, so it preserves the reading there too. -/
theorem gmfrFix_reads_one (dim : Nat) (v : Bool) (h0 : (0:Nat) < dim) (h1 : (1:Nat) < dim)
    (σ : DensityMat dim) (h : ReadsAt dim 1 v σ) : ReadsAt dim 1 v (c_eval (gmfrFix dim) σ) := by
  have n12 : (1:Nat) ≠ 2 := by omega
  have step : ReadsAt dim 1 (!(!v)) (c_eval (gmfrFix dim) σ) :=
    readsAt_embedU_fresh dim 1 (!(!v)) (BaseUCom.X 2) n12 _
      (readsAt_X_flip dim 1 (!v) _
        (readsAt_embedU_comm dim 1 (!v) _
            (proj_comm_crz dim 1 0 1 h1 h0 h1 (by omega) (!v) _) _
          (readsAt_X_flip dim 1 v σ h)))
  rwa [Bool.not_not] at step

/-- ★ …and at the MEASURED wire `2` it clears the carry — this is `hF` of
    `zeroAt_release_cell`, and the only place the correction's `X(2)` is used. -/
theorem gmfrFix_release (dim : Nat) (h0 : (0:Nat) < dim) (h1 : (1:Nat) < dim) (h2 : (2:Nat) < dim)
    (σ : DensityMat dim) (h : OneAt dim 2 σ) : ZeroAt dim 2 (c_eval (gmfrFix dim) σ) := by
  have n21 : (2:Nat) ≠ 1 := by omega
  exact zeroAt_X_of_oneAt dim 2 _
    (readsAt_embedU_fresh dim 2 true (BaseUCom.X 1) n21 _
      (readsAt_embedU_comm dim 2 true _
          (proj_comm_crz dim 2 0 1 h2 h0 h1 (by omega) true _) _
        (readsAt_embedU_fresh dim 2 true (BaseUCom.X 1) n21 σ h)))

/-! ### §15e the driver this row needs is §12b's `specTriple_of_basis_support` — the channel is
NOT unitary, so `specTriple_of_basis_relabel` does not apply: the output is a MIXTURE over the two
measurement outcomes and the record wire `CB` carries the outcome.  What survives is
`satisfiesWriter`'s ONE-SIDED support on the band the `ensures` names, which is exactly
`satisfiesWriter_of_support`. -/

/-! ### §15f ★★★★★★ THE ROW -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gidneyMeasFirstRev` MEETS ITS `ensures`.**

The `assumes` is a five-wire basis band; the channel measures wire `2` and feeds the outcome back
through `X(1); CZ(0,1); X(1); X(2)`.  Wires `0`,`1`,`3`,`4` are carried by `ReadsAt` — the two
`CNOT`s relabel them, `H(2)` and both measurements are transparent to them, and the correction's
`CZ` is diagonal (`proj_comm_crz`).  Wire `2` is the RELEASE and is `zeroAt_release_cell`, whose
clean-slot hypothesis is exactly what `5 ≤ cb` buys. -/
theorem gidneyMeasFirstRev_correct (F : Nat) (c : Ctx) (dim CB : Nat)
    (hdim : 5 ≤ dim) (hCB : CB + 1 ≤ dim) (hcb : 5 ≤ CB) :
    specTriple maGidneyMeasFirstRevReq maDefs (F+7) c dim (gmfrCom dim CB) := by
  have d0 : (0:Nat) < dim := by omega
  have d1 : (1:Nat) < dim := by omega
  have d2 : (2:Nat) < dim := by omega
  have d3 : (3:Nat) < dim := by omega
  have d4 : (4:Nat) < dim := by omega
  have dCB : CB < dim := by omega
  refine specTriple_of_basis_support maGidneyMeasFirstRevReq maDefs (F+7) c dim _ _ _
    gidneyMeasFirstRev_assumes gidneyMeasFirstRev_ensures rfl ?_
  rw [gidneyMeasFirstRev_binders]
  intro xv _hxv
  simp only [underBinders]
  set cc := c.withVar "x" ((xv : Nat) : ℂ) with hcc
  have hlx : cc.lookupVar "x" = ((xv : Nat) : ℂ) := by rw [hcc]; rfl
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((xv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hV : toN (SExpr.evalF maDefs (F+7) cc (SExpr.app "vMFirst" [SExpr.var "x"]))
      = vMFirstNat xv :=
    valN_toN (ma_vMFirst_value F cc (SExpr.var "x") xv (hvx (F+6)))
  have hwir := gidneyFirst_wires maDefs (F+7) cc
  have hin : basisOf maDefs (F+7) cc
      (Writer.ketE (SExpr.var "x") (Band.range Space.q (SExpr.lit 0) (SExpr.lit 5)))
      (fun _ => false) = writeBits [0,1,2,3,4] xv (fun _ => false) := by
    simp only [basisOf, hwir, valN_toN (hvx (F+7))]
  rw [hin, writer_ketE_is_padBand, hwir, hV]
  -- ★ the input assignment, read back
  set g : BasisFn := writeBits [0,1,2,3,4] xv (fun _ => false) with hg
  have g0 : g 0 = Nat.testBit xv 0 := wb5_0 xv
  have g1 : g 1 = Nat.testBit xv 1 := wb5_1 xv
  have g2 : g 2 = Nat.testBit xv 2 := wb5_2 xv
  have g3 : g 3 = Nat.testBit xv 3 := wb5_3 xv
  have g4 : g 4 = Nat.testBit xv 4 := wb5_4 xv
  have gCB : g CB = false := wb5_hi xv CB hcb
  -- ★ the two CNOTs relabel
  set f1 : BasisFn := update g 4 (xor (g 4) (g 2)) with hf1
  set f2 : BasisFn := update f1 3 (xor (f1 3) (f1 2)) with hf2
  have e20 : f2 0 = Nat.testBit xv 0 := by simp only [hf2, hf1, update]; simp [g0]
  have e21 : f2 1 = Nat.testBit xv 1 := by simp only [hf2, hf1, update]; simp [g1]
  have e23 : f2 3 = (Nat.testBit xv 3 ^^ Nat.testBit xv 2) := by
    simp only [hf2, hf1, update]; simp [g2, g3]
  have e24 : f2 4 = (Nat.testBit xv 4 ^^ Nat.testBit xv 2) := by
    simp only [hf2, hf1, update]; simp [g2, g4]
  have e2CB : f2 CB = false := by
    have n3 : ¬ (CB = 3) := by omega
    have n4 : ¬ (CB = 4) := by omega
    simp only [hf2, hf1, update]
    simp [n3, n4, gCB]
  have hc1 : c_eval (Com.embedU (BaseUCom.CNOT 2 4)) (pureOf dim g) = pureOf dim f1 :=
    c_eval_cx_basis dim 2 4 d2 d4 (by omega) g
  have hc2 : c_eval (Com.embedU (BaseUCom.CNOT 2 3)) (pureOf dim f1) = pureOf dim f2 :=
    c_eval_cx_basis dim 2 3 d2 d3 (by omega) f1
  -- ★ so the whole channel is the RELEASE PAIR run on `H(2)` applied to a pure basis state
  have hCeval : c_eval (gmfrCom dim CB) (pureOf dim g)
      = c_eval (Com.useq (Com.meas 2 (Com.embedU (BaseUCom.X CB)) Com.cskip)
                  (Com.meas CB (gmfrFix dim) Com.cskip))
          (c_eval (Com.embedU (BaseUCom.H 2)) (pureOf dim f2)) := by
    show c_eval _ (c_eval (Com.embedU (BaseUCom.H 2))
      (c_eval (Com.embedU (BaseUCom.CNOT 2 3))
        (c_eval (Com.embedU (BaseUCom.CNOT 2 4)) (pureOf dim g)))) = _
    rw [hc1, hc2]
  rw [hCeval]
  set ρH : DensityMat dim := c_eval (Com.embedU (BaseUCom.H 2)) (pureOf dim f2) with hρH
  -- ★ the record slot is clean, which is what `5 ≤ cb` buys
  have hclean : ZeroAt dim CB ρH := by
    have hb : ReadsAt dim CB (f2 CB) (pureOf dim f2) := readsAt_pureOf dim CB f2 dCB
    rw [e2CB] at hb
    have nCB2 : CB ≠ 2 := by omega
    exact readsAt_embedU_fresh dim CB false (BaseUCom.H 2) nCB2 _ hb
  -- ★ the RELEASE — wire 2 comes back to |0⟩
  have hrel : ZeroAt dim 2
      (c_eval (Com.useq (Com.meas 2 (Com.embedU (BaseUCom.X CB)) Com.cskip)
                (Com.meas CB (gmfrFix dim) Com.cskip)) ρH) :=
    zeroAt_release_cell dim 2 CB (by omega) (gmfrFix dim)
      (fun σ hσ => gmfrFix_release dim d0 d1 d2 σ hσ) ρH hclean
  -- ★ the four DATA wires ride through untouched
  have hdata : ∀ w : Nat, w < dim → w ≠ 2 → w ≠ CB →
      (∀ σ : DensityMat dim, ReadsAt dim w (f2 w) σ →
         ReadsAt dim w (f2 w) (c_eval (gmfrFix dim) σ)) →
      ReadsAt dim w (f2 w)
        (c_eval (Com.useq (Com.meas 2 (Com.embedU (BaseUCom.X CB)) Com.cskip)
                  (Com.meas CB (gmfrFix dim) Com.cskip)) ρH) := by
    intro w hw hw2 hwCB hfix
    refine readsAt_meas dim w CB (f2 w) hwCB _ _ hfix (readsAt_cskip dim w (f2 w)) _ ?_
    refine readsAt_meas dim w 2 (f2 w) hw2 _ _
      (fun σ hσ => readsAt_embedU_fresh dim w (f2 w) (BaseUCom.X CB) hwCB σ hσ)
      (readsAt_cskip dim w (f2 w)) _ ?_
    exact readsAt_embedU_fresh dim w (f2 w) (BaseUCom.H 2) hw2 _ (readsAt_pureOf dim w f2 hw)
  have h0' := hdata 0 d0 (by omega) (by omega)
    (fun σ hσ => gmfrFix_reads_off dim 0 (f2 0) d0 d0 d1 (by omega) (by omega) σ hσ)
  have h1' := hdata 1 d1 (by omega) (by omega)
    (fun σ hσ => gmfrFix_reads_one dim (f2 1) d0 d1 σ hσ)
  have h3' := hdata 3 d3 (by omega) (by omega)
    (fun σ hσ => gmfrFix_reads_off dim 3 (f2 3) d3 d0 d1 (by omega) (by omega) σ hσ)
  have h4' := hdata 4 d4 (by omega) (by omega)
    (fun σ hσ => gmfrFix_reads_off dim 4 (f2 4) d4 d0 d1 (by omega) (by omega) σ hσ)
  -- ★ …and that is the band, cell by cell
  refine padBand_support dim [0,1,2,3,4] _ _ ?_
  intro p hp
  simp only [List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · show proj 0 dim (Nat.testBit (vMFirstNat xv) 0) * _ = _
    rw [vMFirst_bit0, ← e20]; exact h0'
  · show proj 1 dim (Nat.testBit (vMFirstNat xv) 1) * _ = _
    rw [vMFirst_bit1, ← e21]; exact h1'
  · show proj 2 dim (Nat.testBit (vMFirstNat xv) 2) * _ = _
    rw [vMFirst_bit2]; exact hrel
  · show proj 3 dim (Nat.testBit (vMFirstNat xv) 3) * _ = _
    rw [vMFirst_bit3, ← e23]; exact h3'
  · show proj 4 dim (Nat.testBit (vMFirstNat xv) 4) * _ = _
    rw [vMFirst_bit4, ← e24]; exact h4'

/-- ★★★★★★ **THE TWO HALVES MEET** — the circuit is not named here; it is whatever the CORPUS
    lowers to, and the spec is whatever the CORPUS parses. -/
theorem gidneyMeasFirstRev_meets_its_spec (F : Nat) (c : Ctx) (dim CB : Nat)
    (hdim : 5 ≤ dim) (hCB : CB + 1 ≤ dim) (hcb : 5 ≤ CB) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("cb", CB)]
            (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM)).toBaseCom
              [] dim [("cb", CB)] 0 = some C) :
    specTriple maGidneyMeasFirstRevReq maDefs (F+7) c dim C := by
  rw [gidneyMeasFirstRev_lower_zero] at hC
  cases hC
  exact gidneyMeasFirstRev_correct F c dim CB hdim hCB hcb

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at `dim = 6`, `cb = 5` — and the lowering is SUPPLIED by
`gidneyMeasFirstRev_lower_zero` rather than assumed, so the row is a theorem about the circuit the file really
parses to, not about a hand-built `Com`.

⚠ `dim = 6` / `cb = 5` is the SMALLEST point admitted by the `requires` (`5 ≤ dim`, `cb + 1 ≤ dim`,
`5 ≤ cb`), and it is NOT degenerate: all five data wires `0..4` exist and are distinct from the
record wire `5`, so the `CX(2,4)`, `CX(2,3)`, the `H(2)`/measure and BOTH branches of the
feed-forward really run.  There is no loop in this gadget, so there is no empty-range failure mode;
what a degenerate point would look like here is `cb < 5`, where the record slot COLLIDES with a data
wire — and that is exactly the case `5 ≤ cb` excludes and the case the row cannot be proved at. -/
theorem gidneyMeasFirstRev_row_is_satisfiable (F : Nat) (c : Ctx) :
    ∃ C : BaseCom 6,
      (FormalRV.QParam.elabAt maGadgets [] 8 [("cb", 5)]
          (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM)).toBaseCom
            [] 6 [("cb", 5)] 0 = some C
      ∧ specTriple maGidneyMeasFirstRevReq maDefs (F+7) c 6 C :=
  ⟨_, gidneyMeasFirstRev_lower_zero 6 5, gidneyMeasFirstRev_correct F c 6 5 (by omega) (by omega) (by omega)⟩

/-! ### §15g THE CONTROLS -/

/-- ⚠ CONTROL 1 — **the `ensures` is not the identity**, so the row is not a claim about a no-op.
    `x = 4` is `|00100⟩`: the carry bit is SET, so both `CX`s fire and the release really clears
    wire `2`.  `24 = 0b11000`. -/
theorem vMFirstNat_is_not_the_identity : vMFirstNat 4 = 24 := by decide

/-- ⚠ CONTROL 2 — **`5 ≤ cb` IS LOAD-BEARING, NOT DECORATION.**  `zeroAt_release_cell` needs the
    record slot to start at `|0⟩`; the `assumes` band writes `x`'s bits over wires `0..4`, so at
    `cb = 2` the slot carries `x`'s bit `2` and is DIRTY on exactly the inputs the gadget exists to
    uncompute.  Here is that dirty slot, at the `x = 4` of CONTROL 1. -/
theorem gidneyMeasFirstRev_slot_is_dirty_below_five :
    writeBits [0,1,2,3,4] 4 (fun _ => false) 2 = true := by
  rw [wb5_2 4]; decide

/-- ⚠ CONTROL 3 — the band the `ensures` names really is the five data wires, and the record wire
    of the witness (`5`) is OUTSIDE it. -/
theorem gidneyMeasFirstRev_band_is_five_wires (de : DefEnv) (F : Nat) (c : Ctx) :
    Band.wires de F c (Band.range Space.q (SExpr.lit 0) (SExpr.lit 5)) = [0,1,2,3,4] :=
  gidneyFirst_wires de F c

/-! ## §16 ★★★★★★ `measANDNRelease` — THE RELEASE CELL AS AN **EXPLICIT** MIXTURE

```
gadget measANDNRelease[q: anc+1, c: s+1](r, tgt, anc, s):
  H(anc)
  measure anc ↦ c[s]
  when c[s]: X(tgt); CZ(r, tgt); X(tgt); X(anc)
ensures {{ |relV(anc, x)⟩_q[0, anc+1) }}
```

★ The release cell with its wires left FREE — §13/§14/§15 are the three places the reverse sweep
instantiates it, and this block is the shape they all are.  ⚠ It is the one of the four whose row
NAMES the mixture: §16f's driver hands the row an `∃ σ`, `marCell_channel` supplies the two-term
`mxInto_chan_mixture` output as that `σ`, and `measANDNRelease_output_is_not_pure` then PROVES that
no `pureOf` equals it — so `specTriple_of_basis_relabel` and `specTriple_of_range_row` are both
unusable here as a matter of fact, not of convenience.

⚠ `anc < s` is the block's `requires` and it is what makes the record slot start CLEAR;
`mxInto_chan_mixture`'s `f s = false` is exactly that, and without it the record write would cancel
against an already-set slot and the reset would never fire. -/

/-! ### §16a the `relV` define — pinned and read as a value in §12a, shared with §13–§15. -/

/-! ### §16b the LOWERED release cell, and the `rfl` pin that says it is the file's -/

/-- `H anc ⨾ measure anc ↦ c[s] ⨾ when c[s]: (X tgt ⨾ CZ r tgt ⨾ X tgt ⨾ X anc)`, lowered.
    ⚠ `Parser.parseBlock` RIGHT-folds a statement list, so the four-statement `when` body is
    `X ⨾ (CZ ⨾ (X ⨾ X))` — NOT `mxIntoCell`'s `(X ⨾ CZ ⨾ X) ⨾ X`.  The two associations are
    the SAME channel, and §16d crosses between them by `rfl` at `c_eval`. -/
noncomputable def marCell (dim r t a s : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H a))
    (Com.useq (Com.meas a (Com.embedU (BaseUCom.X s)) Com.cskip)
      (Com.meas s
        (Com.useq (Com.embedU (BaseUCom.X t))
          (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz r t
              (-(Real.pi / (2:ℝ) ^ (0:Nat)))))
            (Com.useq (Com.embedU (BaseUCom.X t)) (Com.embedU (BaseUCom.X a)))))
        Com.cskip))

theorem measANDNRelease_lower (dim off R T A S : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("r",R),("tgt",T),("anc",A),("s",S)]
        (Circ.call "measANDNRelease"
          [GExpr.var "r", GExpr.var "tgt", GExpr.var "anc", GExpr.var "s"] MapExpr.idM)).toBaseCom
          [] dim [("r",R),("tgt",T),("anc",A),("s",S)] off
      = some (marCell dim (off+R) (off+T) (off+A) S) := rfl

/-! ### §16c the pins of the spec half -/

theorem measANDNRelease_binders : maMeasANDNReleaseReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (.var "anc") (.lit 1))))] := rfl

theorem measANDNRelease_assumes : maMeasANDNReleaseReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (.var "anc") (.lit 1)))) } := rfl

theorem measANDNRelease_ensures : maMeasANDNReleaseReq.ensures
    = some { ket := .w (.ketE (.app "relV" [.var "anc", .var "x"])
        (.range .q (.lit 0) (SExpr.add (.var "anc") (.lit 1)))) } := rfl

/-! ### §16d the CHANNEL — a two-term MIXTURE, borrowed whole from `mxInto_chan_mixture` -/

theorem marFix_toBaseCom0 (dim R T : Nat) :
    (maFix (GExpr.lit R) (GExpr.lit T)).toBaseCom [] dim [] 0
      = some (Com.useq (Com.embedU (BaseUCom.X T))
          (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz R T
              (-(Real.pi / (2:ℝ) ^ (0:Nat)))))
            (Com.embedU (BaseUCom.X T)))) := by
  rw [maFix_toBaseCom]
  simp only [Nat.zero_add]
  rfl

/-- the classical fixup `X t ; CZ r t ; X t` is INERT on a scalar multiple of a basis state —
    `mxInto_chan_mixture`'s only demand on it. -/
theorem marFix_inert (dim R T : Nat) (hR : R < dim) (hT : T < dim) (hRT : R ≠ T)
    (z : ℂ) (g : Nat → Bool) :
    c_eval (Com.useq (Com.embedU (BaseUCom.X T))
              (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz R T
                  (-(Real.pi / (2:ℝ) ^ (0:Nat)))))
                (Com.embedU (BaseUCom.X T))) : BaseCom dim)
        (z • pureOf dim g)
      = z • pureOf dim g :=
  maFix_fixes_smul_pureOf dim [] [] 0 (GExpr.lit R) (GExpr.lit T)
    (by simpa using hR) (by simpa using hT) hRT _ (marFix_toBaseCom0 dim R T) z g

/-- ★★★★★★ **THE CELL'S CHANNEL, EXACTLY.**  ⚠ The `:=` is the ASSOCIATION BRIDGE: the corpus's
    right-folded `when` body and `mxIntoCell`'s left-folded one are DEFEQ at `c_eval`. -/
theorem marCell_channel (dim R T A S : Nat)
    (hR : R < dim) (hT : T < dim) (hRT : R ≠ T)
    (hA : A < dim) (hS : S < dim) (hAS : A ≠ S)
    (f : Nat → Bool) (hf : f S = false) :
    c_eval (marCell dim R T A S) (pureOf dim f)
      = ((1:ℂ)/2) • pureOf dim (update (update f A false) S true)
        + ((1:ℂ)/2) • pureOf dim (update f A false) :=
  mxInto_chan_mixture dim A S hA hS hAS
    (Com.useq (Com.embedU (BaseUCom.X T))
      (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz R T
          (-(Real.pi / (2:ℝ) ^ (0:Nat)))))
        (Com.embedU (BaseUCom.X T))))
    (marFix_inert dim R T hR hT hRT) f hf


/-! ⚠ **THE `bandMix` READING OF THIS CELL IS DELIBERATELY *NOT* RESTATED IN LEAN.**  The mixture
above is exactly `MeasAdder.bandMix dim S 1 (update f A false)` — the MeasAdder layer's own name
for a ONE-slot record mixture, peeled at slot `s` — so this row's output is the `n = 1` cell of the
`measAdder_S` ledger, not a new shape, and `MeasAdder.bandMix_succ_low` composes it.  Saying that
here would drag `FormalRV.QParamSpec.MeasAdder` (and behind it `ExH_QFT` and the Born rail) into
this lane's import closure for one corollary that unfolds by `bandMix_zero` + `add_comm`.  The fact
belongs on the MeasAdder side of the boundary; `marCell_channel` above is the interface it needs,
and it is stated in the two-term form that side already consumes. -/

/-! ### §16e the two facts a MIXTURE owes that a pure state does not -/

/-- ⚠⚠ `outer_conjTranspose` is RANK-ONE.  A `bandMix`/two-term mixture is not a `v * vᴴ`, so
    `satisfiesWriter_of_support`'s `hσ` needs this instead. -/
theorem mix2_conjTranspose (dim : Nat) (g h : BasisFn) :
    (((1:ℂ)/2) • pureOf dim g + ((1:ℂ)/2) • pureOf dim h)ᴴ
      = ((1:ℂ)/2) • pureOf dim g + ((1:ℂ)/2) • pureOf dim h := by
  have hs : star ((1:ℂ)/2) = ((1:ℂ)/2) := by simp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hs,
    show (pureOf dim g)ᴴ = pureOf dim g from outer_conjTranspose _,
    show (pureOf dim h)ᴴ = pureOf dim h from outer_conjTranspose _]

/-- …and the writer's projector distributes over the mixture. -/
theorem mix2_proj (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (w : Writer)
    (g h : BasisFn)
    (hg : Writer.proj de fuel c dim w * pureOf dim g = pureOf dim g)
    (hh : Writer.proj de fuel c dim w * pureOf dim h = pureOf dim h) :
    Writer.proj de fuel c dim w * (((1:ℂ)/2) • pureOf dim g + ((1:ℂ)/2) • pureOf dim h)
      = ((1:ℂ)/2) • pureOf dim g + ((1:ℂ)/2) • pureOf dim h := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hg, hh]

/-! ### §16f the DRIVER — §4's `specTriple_of_basis_relabel`, with the output free to be MIXED

⚠ `specTriple_of_basis_relabel` (Rail §4) and `specTriple_of_range_row` (Rail §9d) BOTH end in
`c_eval C ρin = pureOf dim (act c')`, and `mxInto_output_not_pureOf` proves NO `pureOf` equals a
release cell's output.  So neither driver can carry a measuring row: what a MIXTURE owes is the
`satisfiesWriter` support fact directly.  ★ The `∃ σ` is pinned by its third conjunct, so it
cannot be met vacuously. -/
theorem specTriple_of_basis_mixture
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre post : Writer)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpre : isBasisWriter pre = true)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        ∃ σ : DensityMat dim,
          σᴴ = σ
          ∧ Writer.proj de fuel c' dim post * σ = σ
          ∧ c_eval C (pureOf dim (basisOf de fuel c' pre (fun _ => false))) = σ)) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  obtain ⟨σ, hσ, hp, hch⟩ := hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ hpre]
  show satisfiesWriter de fuel c' dim post (c_eval C (pureOf dim _))
  rw [hch]
  exact satisfiesWriter_of_support _ _ _ _ _ _ hσ hp

/-! ### §16g the ensures CELLS — both branches of the mixture read the same band -/

theorem mar_cells (F : Nat) (cc : Ctx) (dim A jx : Nat)
    (hW : SExpr.evalF maDefs (F+2) cc (SExpr.add (SExpr.var "anc") (SExpr.lit 1))
            = ((A+1 : Nat) : ℂ))
    (hVal : SExpr.evalF maDefs (F+2) cc (SExpr.app "relV" [SExpr.var "anc", SExpr.var "x"])
            = ((relNat A jx : Nat) : ℂ))
    (hAd : A < dim) (g : BasisFn)
    (hg : ∀ k, k < A + 1 →
        g k = update (writeBits (List.range (A+1)) jx (fun _ => false)) A false k) :
    ∀ p ∈ writerCells maDefs (F+2) cc
        (Writer.ketE (SExpr.app "relV" [SExpr.var "anc", SExpr.var "x"])
          (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.var "anc") (SExpr.lit 1)))),
      p.1 < dim ∧ g p.1 = p.2 := by
  intro p hp
  obtain ⟨hlt, hval⟩ :=
    writerCells_range_mem maDefs (F+2) cc _ _ (A+1) (relNat A jx) hW hVal p hp
  refine ⟨by omega, ?_⟩
  rw [hg p.1 hlt, hval]
  by_cases hpa : p.1 = A
  · subst hpa
    rw [update_eq, relNat_bit_self]
  · rw [update_neq _ _ _ _ hpa, writeBits_range, if_pos hlt, relNat_bit_other _ _ _ hpa]

/-! ### §16h ★★★★★★ THE ROW -/

set_option maxHeartbeats 1000000 in
theorem measANDNRelease_correct (F : Nat) (c : Ctx) (dim R T A S : Nat)
    (hancC : c.lookupVar "anc" = (A : ℂ))
    (hRA : R < A) (hTA : T < A) (hRT : R ≠ T)
    (hAd : A < dim) (hSd : S < dim) (hAS : A < S) :
    specTriple maMeasANDNReleaseReq maDefs (F+2) c dim (marCell dim R T A S) := by
  refine specTriple_of_basis_mixture maMeasANDNReleaseReq maDefs (F+2) c dim _ _ _
    measANDNRelease_assumes measANDNRelease_ensures rfl ?_
  rw [measANDNRelease_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  have hlanc : cc.lookupVar "anc" = (A : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hancC
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hva : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "anc") = (A : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlanc
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hW : ∀ f, SExpr.evalF maDefs f cc (SExpr.add (.var "anc") (.lit 1))
      = ((A+1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ A 1 (hva f) (valN_lit _ _ _ _)
  have hVal : SExpr.evalF maDefs (F+2) cc (SExpr.app "relV" [.var "anc", .var "x"])
      = ((relNat A jx : Nat) : ℂ) :=
    ma_relV_value F cc (.var "anc") (.var "x") A jx (hva (F+1)) (hvx (F+1))
  set f0 : BasisFn := writeBits (List.range (A+1)) jx (fun _ => false) with hf0
  -- the record slot lies ABOVE the band, so it starts CLEAR — this is `anc < s` being spent.
  have hfS : f0 S = false := by
    rw [hf0, writeBits_range, if_neg (by omega)]
  have hbasis : basisOf maDefs (F+2) cc
      (Writer.ketE (SExpr.var "x")
        (Band.range Space.q (SExpr.lit 0) (SExpr.add (.var "anc") (.lit 1))))
      (fun _ => false) = f0 := by
    simp only [basisOf, wires_range_zero maDefs (F+2) cc _ (A+1) (hW (F+2)),
      valN_toN (hvx (F+2)), hf0]
  refine ⟨((1:ℂ)/2) • pureOf dim (update (update f0 A false) S true)
            + ((1:ℂ)/2) • pureOf dim (update f0 A false), mix2_conjTranspose dim _ _, ?_, ?_⟩
  · refine mix2_proj maDefs (F+2) cc dim _ _ _ ?_ ?_
    · exact writer_proj_support maDefs (F+2) cc dim _ rfl _
        (mar_cells F cc dim A jx (hW (F+2)) hVal hAd _
          (fun k hk => by rw [update_neq _ _ _ _ (by omega : k ≠ S)]))
    · exact writer_proj_support maDefs (F+2) cc dim _ rfl _
        (mar_cells F cc dim A jx (hW (F+2)) hVal hAd _ (fun _ _ => rfl))
  · rw [hbasis]
    exact marCell_channel dim R T A S (by omega) (by omega) hRT hAd hSd (by omega) f0 hfS

/-! ### §16i ⚠⚠ THE ANTI-VACUITY WITNESS — at the SMALLEST NON-DEGENERATE PARAMETER POINT

`r < anc ∧ tgt < anc ∧ r ≠ tgt` needs TWO distinct wires strictly below `anc`, so `anc ≥ 2`;
`anc < s` then forces `s ≥ 3` and `s < dim` forces `dim ≥ 4`.  ⇒ `(r,tgt,anc,s,dim) = (0,1,2,3,4)`
is the SMALLEST point the `requires` admits at all, and every cell of the gadget is live there:
the band `q[0,3)` is three real wires, the `CZ` runs on two DISTINCT in-band wires `0`/`1`, the
measured ancilla `2` is inside the band, and the record slot `3` is a real wire outside it.
The `∀ x < 2^(anc+1) = 8` prefix ranges over EIGHT basis inputs, so no branch is empty.
★ The lowering is SUPPLIED by `measANDNRelease_lower`, not assumed. -/
theorem measANDNRelease_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 4,
      (FormalRV.QParam.elabAt maGadgets [] 8 [("r",0),("tgt",1),("anc",2),("s",3)]
          (Circ.call "measANDNRelease"
            [GExpr.var "r", GExpr.var "tgt", GExpr.var "anc", GExpr.var "s"]
            MapExpr.idM)).toBaseCom [] 4 [("r",0),("tgt",1),("anc",2),("s",3)] 0 = some C
      ∧ specTriple maMeasANDNReleaseReq maDefs (F+2)
          { vars := [("anc", ((2:Nat) : ℂ))] } 4 C := by
  refine ⟨_, measANDNRelease_lower 4 0 0 1 2 3, ?_⟩
  exact measANDNRelease_correct F _ 4 0 1 2 3 (by simp [Ctx.lookupVar])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- ★★★★★★ **THE TWO HALVES MEET** — the circuit is whatever the CORPUS lowers to. -/
theorem measANDNRelease_meets_its_spec (F : Nat) (c : Ctx) (dim R T A S : Nat)
    (hancC : c.lookupVar "anc" = (A : ℂ))
    (hRA : R < A) (hTA : T < A) (hRT : R ≠ T)
    (hAd : A < dim) (hSd : S < dim) (hAS : A < S)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("r",R),("tgt",T),("anc",A),("s",S)]
            (Circ.call "measANDNRelease"
              [GExpr.var "r", GExpr.var "tgt", GExpr.var "anc", GExpr.var "s"]
              MapExpr.idM)).toBaseCom [] dim [("r",R),("tgt",T),("anc",A),("s",S)] 0 = some C) :
    specTriple maMeasANDNReleaseReq maDefs (F+2) c dim C := by
  rw [measANDNRelease_lower] at hC
  cases hC
  simpa using measANDNRelease_correct F c dim R T A S hancC hRA hTA hRT hAd hSd hAS

/-- ⚠⚠ …AND THE PARAMETER POINT REALLY IS ADMITTED BY THE PARSED `requires`.  Without this the
    witness above could sit outside the block's own precondition and prove nothing about it
    (`unsatisfiable-hypothesis-passes-every-gate`). -/
theorem measANDNRelease_requires_is_satisfiable (F : Nat) :
    maMeasANDNReleaseReq.pre maDefs (F+2)
      { vars := [("dim", ((4:Nat) : ℂ)), ("r", ((0:Nat) : ℂ)), ("tgt", ((1:Nat) : ℂ)),
                 ("anc", ((2:Nat) : ℂ)), ("s", ((3:Nat) : ℂ))] } := by
  intro j _hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SProp'.holds, CmpOp.rel, SExpr.evalF, Ctx.lookupVar, Ctx.withVar, toI]

/-- ★★★★★★ **WHY §16f HAD TO EXIST.**  The cell's output is a MIXTURE: no `pureOf` equals it, so
    Rail §4's `specTriple_of_basis_relabel` and §9d's `specTriple_of_range_row` — whose last
    hypothesis is `c_eval C ρin = pureOf dim (act c')` — are BOTH unusable here, not merely
    inconvenient.  ⇒ this row could not have been a copy of the twelve above it. -/
theorem measANDNRelease_output_is_not_pure (dim R T A S : Nat)
    (hR : R < dim) (hT : T < dim) (hRT : R ≠ T) (hA : A < dim) (hS : S < dim) (hAS : A ≠ S)
    (f : Nat → Bool) (hf : f S = false) (g : Nat → Bool) :
    c_eval (marCell dim R T A S) (pureOf dim f) ≠ pureOf dim g := by
  rw [marCell_channel dim R T A S hR hT hRT hA hS hAS f hf]
  exact FormalRV.QParamSpec.MeasAdder.mxInto_output_not_pureOf dim A S hS hAS f hf g

/-! ## §17 ★★★★★★ `vRevSeg` AS A VALUE — the last `define` in this file with no `Nat` model

★ Every other `v*` define here has a `*Nat` companion and a fuel-bounded `ma_*_value` lemma;
`vRevSeg` and `vAll` were the two that did not, and they are exactly the two the OPEN rows
(`gidneyMeasReverse`, `gidneyAddMeasured`) name in their `ensures`.  This closes the first.

⚠⚠⚠ **RETRACTED 2026-08-25 — THE PARAGRAPH THAT STOOD HERE WAS FALSE, AND `gidneyMeasReverse`,
`gidneyAddMeasured` AND `measAdder` ARE ALL CLOSED IN §18 BELOW.**

It claimed: "There is no composition rule in this lane, and the asymmetry is structural rather than
an oversight … there is no `vMIntAct`/`vMLastAct`/`vMFirstAct` for the reverse ones … the blocker is
the same one `gadgetPaper` has: THE CORPUS CANNOT CARRY A STATEMENT THROUGH A MEASUREMENT.  What is
owed is a frame rule … or `specTriple`'s `none` arm restated … both changes to `QParamMeaning.lean`."

Every clause of that is wrong, and each was refuted by CHECKING rather than reasoning:
* **These rows never sat on the `none` arm at all.**  `#eval` of
  `(Req.ensures.bind Assertion.asWriter).isSome` is `true` for all three — they take the SOUND
  writer/stabilisation arm.  `asWriter` returns `none` iff the ket is a Σ-SUM, NOT because a block
  measures.  So the shared-blocker-with-`gadgetPaper` claim was a category error.
* **The composition calculus already EXISTS, is PROVED, is circuit-parametric, and this lane
  ALREADY IMPORTS IT**: `MeasAdderState.MxL` / `MxL_push'` / `MxL_seq'` / `Frames_*`,
  `MeasAdder.bandMix` / `bandMix_succ_low`, and `vMLast`/`vMInt`/`vMFirst`/`vRevSeg`/`vAll` as
  BasisFn actions — i.e. the very `vM*Act`s it says do not exist, under different names.
* **NOTHING in `QParamMeaning.lean` had to change and no frame rule was needed.**  The writer's
  projector distributes over the mixture (`bandMix_support`) because every branch differs ONLY on
  record slots, and those sit above the data band by the block's own `3*n ≤ cb`.
* And `specTriple_of_basis_mixture` (§16f) was ALREADY built for exactly this — a measuring row
  whose output is a mixture — with `measANDNRelease_correct` (§16h) as its worked example.

⇒ **A "STRUCTURAL" BLOCKER IN A DOCSTRING IS A HYPOTHESIS.**  Grep the lemma's STATEMENT and `#eval`
the row's arm before believing one — including one written here.

★ The value chain below is genuine and is consumed by §18. -/

/-- the Nat reading of the file's `vRevSeg`.  ⚠ `vRevSeg(m+1,j,x) = vMInt(j - m, vRevSeg(m,j,x))`,
    so the recursion applies `vMInt` at a DESCENDING index and the innermost application is at
    `j`, not at `j - m`. -/
def vRevSegNat : Nat → Nat → Nat → Nat
  | 0,     _, x => x
  | m + 1, j, x => vMIntNat (j - m) (vRevSegNat m j x)

abbrev vRevSegBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "m") (.lit 0) (.var "x")
    (SExpr.app "vMInt"
      [SExpr.sub (.var "j") (SExpr.sub (.var "m") (.lit 1)),
       SExpr.app "vRevSeg" [SExpr.sub (.var "m") (.lit 1), .var "j", .var "x"]])

theorem vRevSeg_lookup : maDefs.find? (fun p => p.1 == "vRevSeg")
    = some ("vRevSeg", { params := ["m","j","x"], body := vRevSegBody }) := rfl

theorem ma_vRevSeg_unfold (F : Nat) (c : Ctx) (M J X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vRevSeg" [M, J, X])
      = SExpr.evalF maDefs F
          { c with vars := [("m", SExpr.evalF maDefs F c M),
                            ("j", SExpr.evalF maDefs F c J),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vRevSegBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vRevSeg_lookup]
  rfl

/-- ★★★★★★ **`vRevSeg` AS A VALUE.**

⚠⚠ **THE FUEL GROWS BY TWO PER LEVEL AND THE CONSTANT IS `ma_vMInt_value`'s, NOT MINE.**  That
lemma puts its call at `F+8` with its arguments at `F+7`; the recursive `vRevSeg` sits in an
ARGUMENT, so one level costs 1 to enter `vRevSeg` plus the gap `vMInt` opens.  The bound is
`F + 2*m + 9`, and at level `m+1` the inner call lands at exactly `F + 2*m + 9` — the IH.

⚠ `hmj : m ≤ j` IS LOAD-BEARING, NOT HOUSEKEEPING.  `ma_vMInt_value` demands `1 ≤ I`, and the
index here is `j - m`; at `m = j` the innermost application is `vMInt 1` and one step further
would be `vMInt 0`, which that lemma refuses.  The corpus meets it exactly: the row instantiates
at `m = j = n-2`. -/
theorem ma_vRevSeg_value (j x : Nat) :
    ∀ (m F : Nat) (c : Ctx) (Me Je Xe : SExpr), m ≤ j →
      (∀ f, SExpr.evalF maDefs f c Me = (m : ℂ)) →
      (∀ f, SExpr.evalF maDefs f c Je = (j : ℂ)) →
      -- ⚠⚠ ONE FUEL, NOT `∀ f`, AND THE DIFFERENCE IS THE WHOLE LEMMA'S REACHABILITY.
      --   `SExpr.evalF`'s zero-fuel arm is `| 0, _, .app _ _ => 0` (QParamExpr.lean:443), so a
      --   `∀ f` hypothesis on `Xe` FORCES `x = 0` the moment `Xe` is an application — and the row
      --   this lemma exists for puts `vMLast[n-1, x]` in exactly that slot.  Stated with `∀ f`
      --   the lemma is UNSATISFIABLE at its own use site: green, clean, and unusable.
      SExpr.evalF maDefs (F + 2*m + 8) c Xe = (x : ℂ) →
      SExpr.evalF maDefs (F + 2*m + 9) c (SExpr.app "vRevSeg" [Me, Je, Xe])
        = ((vRevSegNat m j x : Nat) : ℂ) := by
  intro m
  induction m with
  | zero =>
      intro F c Me Je Xe _ hM hJ hX
      have hf : F + 2*0 + 9 = (F+8) + 1 := by omega
      rw [hf, ma_vRevSeg_unfold (F+8) c Me Je Xe, hM (F+8), hJ (F+8),
          show SExpr.evalF maDefs (F+8) c Xe = ((x : Nat) : ℂ) by simpa using hX]
      set c' : Ctx := { c with vars := [("m", ((0:Nat):ℂ)), ("j", ((j:Nat):ℂ)),
                                        ("x", ((x:Nat):ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq maDefs (F+8) c' _ _ _ _ 0 0 (vRevSegNat 0 j x)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) (fun _ => ?_) (fun h => absurd rfl h)
      show SExpr.evalF maDefs (F+8) c' (SExpr.var "x") = _
      exact valN_var _ _ _ _ _ rfl
  | succ M ih =>
      intro F c Me Je Xe hmj hM hJ hX
      have hf : F + 2*(M+1) + 9 = (F + 2*M + 10) + 1 := by omega
      rw [hf, ma_vRevSeg_unfold (F + 2*M + 10) c Me Je Xe,
          hM (F + 2*M + 10), hJ (F + 2*M + 10),
          show SExpr.evalF maDefs (F + 2*M + 10) c Xe = ((x : Nat) : ℂ) by simpa using hX]
      set c' : Ctx := { c with vars := [("m", (((M+1):Nat):ℂ)), ("j", ((j:Nat):ℂ)),
                                        ("x", ((x:Nat):ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq maDefs (F + 2*M + 10) c' _ _ _ _ (M+1) 0 (vRevSegNat (M+1) j x)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) (fun h => absurd h (by omega)) (fun _ => ?_)
      -- the index `j - (m-1)` and the recursive call, both at `F + 2*M + 9`
      have hidx : ∀ f, SExpr.evalF maDefs f c'
          (SExpr.sub (.var "j") (SExpr.sub (.var "m") (.lit 1))) = (((j - M : Nat)) : ℂ) := by
        intro f
        have h1 : SExpr.evalF maDefs f c' (SExpr.sub (.var "m") (.lit 1))
            = ((M : Nat) : ℂ) := by
          have := valN_sub maDefs f c' (.var "m") (.lit 1) (M+1) 1
            (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _)
          simpa using this
        exact valN_sub maDefs f c' (.var "j") (SExpr.sub (.var "m") (.lit 1)) j M
          (valN_var maDefs f c' "j" j rfl) h1 (by omega)
      have hrec : SExpr.evalF maDefs (F + 2*M + 9) c'
          (SExpr.app "vRevSeg" [SExpr.sub (.var "m") (.lit 1), .var "j", .var "x"])
          = ((vRevSegNat M j x : Nat) : ℂ) := by
        refine ih F c' (SExpr.sub (.var "m") (.lit 1)) (.var "j") (.var "x") (by omega)
          (fun f => ?_)
          (fun f => valN_var maDefs f c' "j" j rfl)
          (valN_var maDefs _ c' "x" x rfl)
        have := valN_sub maDefs f c' (.var "m") (.lit 1) (M+1) 1
          (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _)
        simpa using this
      have hfm : F + 2*M + 10 = (F + 2*M + 2) + 8 := by omega
      rw [hfm]
      show SExpr.evalF maDefs ((F + 2*M + 2) + 8) c' (SExpr.app "vMInt" [_, _]) = _
      refine ma_vMInt_value (F + 2*M + 2) c' _ _ (j - M) (vRevSegNat M j x) ?_ ?_ (by omega)
      · have : F + 2*M + 2 + 7 = F + 2*M + 9 := by omega
        rw [this]; exact hidx _
      · have : F + 2*M + 2 + 7 = F + 2*M + 9 := by omega
        rw [this]; exact hrec

/-- ⚠⚠ ANTI-VACUITY — reachable over the corpus's own `maDefs` at `m = j = 2`: two real levels of
the `vMInt` nesting, indices `2` then `1` (the tightest `1 ≤ I` allows), AT A VALUE THAT MOVES.

⚠⚠ **THE FIRST VERSION OF THIS WITNESS WAS ITSELF VACUOUS, TWICE OVER.**  It used `x = 7`, and
`vRevSegNat 2 2 7 = 7` — the IDENTITY, so the lemma would have stayed green if `vRevSeg` were
`fun _ _ x => x`.  `x = 292 ↦ 1732` is a genuine three-stage move; 3072 of the first 4096 inputs
move, so hitting a fixed point was luck, not scarcity. -/
theorem ma_vRevSeg_value_is_satisfiable (F : Nat) (c : Ctx) :
    SExpr.evalF maDefs (F + 2*2 + 9) c
        (SExpr.app "vRevSeg" [.lit 2, .lit 2, .lit 292])
      = ((vRevSegNat 2 2 292 : Nat) : ℂ) :=
  ma_vRevSeg_value 2 292 2 F c _ _ _ (by omega)
    (fun _ => valN_lit _ _ _ _) (fun _ => valN_lit _ _ _ _) (valN_lit _ _ _ _)

/-- ★ and the witness really is non-degenerate — the value MOVES. -/
theorem ma_vRevSeg_witness_is_not_the_identity : vRevSegNat 2 2 292 ≠ 292 := by decide

/-! ### the LOOP ⟷ DEFINE bridge

★ The gadget body is `for 0 ≤ k < n-2: gidneyMeasInteriorRev(n-2-k, …)`, i.e. a `foldl` applying
`vMInt` at a DESCENDING index; the `define` is a right-nested recursion.  This says they are the
same function — the same shape `majWordN_foldl` and `bandWordN_foldl` carry for their words.

⚠ THE DIRECTIONS AGREE, AND THAT IS CHECKED HERE RATHER THAN ASSUMED.  `(List.range m).foldl`
applies `k = 0` FIRST, and `vRevSegNat (m+1)` applies `vMIntNat (j-m)` OUTERMOST — i.e. LAST.  So
the loop's first trip is the recursion's innermost application.  Had they disagreed the row would
need a `List.reverse`, which is what `inverse-folds-peel-opposite-ends` records going wrong. -/
theorem vRevSegNat_foldl (j x : Nat) : ∀ m : Nat,
    (List.range m).foldl (fun v k => vMIntNat (j - k) v) x = vRevSegNat m j x := by
  intro m
  induction m with
  | zero => rfl
  | succ M ih => rw [List.range_succ, List.foldl_append, ih]; rfl

/-- ⚠ and the loop's own index spelling — trip `k` of `for k < n-2` calls `gidneyMeasInteriorRev`
    at `n-2-k`, which is `j - k` at `j := n-2`.  Stated so the row does not have to re-derive it. -/
theorem vRevSegNat_foldl_at (n x : Nat) :
    (List.range (n-2)).foldl (fun v k => vMIntNat ((n-2) - k) v) x
      = vRevSegNat (n-2) (n-2) x :=
  vRevSegNat_foldl (n-2) x (n-2)

#print axioms ma_vRevSeg_value
#print axioms ma_vRevSeg_value_is_satisfiable
#print axioms vRevSegNat_foldl

end FormalRV.QParamSpec.CorpusMeasAdder

/-! # §18  THE THREE PROGRAM/COMPOSITE ROWS — `gidneyMeasReverse`, `gidneyAddMeasured`, `measAdder`.

⚠ §17's blocker paragraph is RETRACTED IN PLACE (see the ⚠⚠⚠ note there): the composition calculus
it called missing already EXISTS, this lane already imports it, and these rows were never on the
`none` arm.  Nothing in `QParamMeaning.lean` changed. -/


namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open Matrix

/-! ## P1 `bandMix` is Hermitian and lives under any projector that only reads BELOW the band -/

theorem bandMix_conjT (dim cb : Nat) : ∀ (m : Nat) (g : BasisFn),
    (bandMix dim cb m g)ᴴ = bandMix dim cb m g := by
  intro m
  induction m with
  | zero => intro g; exact outer_conjTranspose _
  | succ m ih =>
      intro g
      have hs : star ((1:ℂ)/2) = ((1:ℂ)/2) := by simp
      show (((1:ℂ)/2) • (bandMix dim cb m g + bandMix dim cb m (update g (cb+m) true)))ᴴ = _
      rw [Matrix.conjTranspose_smul, hs, Matrix.conjTranspose_add, ih g,
        ih (update g (cb+m) true)]
      rfl

theorem bandMix_support (dim cb : Nat) (P : DensityMat dim) : ∀ (m : Nat) (g : BasisFn),
    (∀ h : BasisFn, (∀ k, k < cb → h k = g k) → P * pureOf dim h = pureOf dim h) →
      P * bandMix dim cb m g = bandMix dim cb m g := by
  intro m
  induction m with
  | zero => intro g hg; exact hg g (fun _ _ => rfl)
  | succ m ih =>
      intro g hg
      show P * (((1:ℂ)/2) • (bandMix dim cb m g + bandMix dim cb m (update g (cb+m) true))) = _
      rw [Matrix.mul_smul, Matrix.mul_add, ih g hg,
        ih (update g (cb+m) true) (fun h hh => hg h (fun k hk => by
          rw [hh k hk, update_neq g (cb+m) k true (by omega)]))]
      rfl

/-! ## P2 the Nat model and the BasisFn model of the reverse cells agree on a band -/

theorem cxA_eq_cxAct (a b : Nat) : cxA a b = cxAct a b := rfl

theorem relA_eq_cxAct (w : Nat) : relA w = cxAct w w := by
  funext f k
  show update f w false k = update f w (xor (f w) (f w)) k
  rw [Bool.xor_self]

theorem relA_band (W w v : Nat) (hw : w < W) :
    relA w (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (relNat w v) (fun _ => false) := by
  rw [relA_eq_cxAct, cxAct_band W w w v hw hw, relNat_eq_cxNat]

theorem vMLast_band (W I v : Nat) (h : 3*I+3 ≤ W) :
    vMLast I (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (vMLastNat I v) (fun _ => false) := by
  show relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) _) = _
  rw [cxA_eq_cxAct, cxAct_band W (3*(I-1)+2) (3*I+2) v (by omega) (by omega),
    relA_band W (3*I+2) _ (by omega)]
  rfl

theorem vMInt_band (W I v : Nat) (h : 3*I+5 ≤ W) :
    vMInt I (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (vMIntNat I v) (fun _ => false) := by
  show relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) (cxA (3*I+2) (3*(I+1))
        (cxA (3*I+2) (3*(I+1)+1) _))) = _
  rw [cxA_eq_cxAct, cxA_eq_cxAct, cxA_eq_cxAct,
    cxAct_band W (3*I+2) (3*(I+1)+1) v (by omega) (by omega),
    cxAct_band W (3*I+2) (3*(I+1)) _ (by omega) (by omega),
    cxAct_band W (3*(I-1)+2) (3*I+2) _ (by omega) (by omega),
    relA_band W (3*I+2) _ (by omega)]
  rfl

theorem vMFirst_band (W v : Nat) (h : 5 ≤ W) :
    vMFirst (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (vMFirstNat v) (fun _ => false) := by
  show relA 2 (cxA 2 3 (cxA 2 4 _)) = _
  rw [cxA_eq_cxAct, cxA_eq_cxAct,
    cxAct_band W 2 4 v (by omega) (by omega),
    cxAct_band W 2 3 _ (by omega) (by omega),
    relA_band W 2 _ (by omega)]
  rfl

theorem vRevSeg_band (W J : Nat) (h : 3*J+5 ≤ W) : ∀ (m v : Nat),
    vRevSeg J m (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W) (vRevSegNat m J v) (fun _ => false) := by
  intro m
  induction m with
  | zero => intro v; rfl
  | succ m ih =>
      intro v
      show vMInt (J - m) (vRevSeg J m _) = _
      rw [ih v, vMInt_band W (J - m) _ (by omega)]
      rfl

end FormalRV.QParamSpec.CorpusMeasAdder

/-! ## P3 the release cell's channel, ONCE, in `bandMix` form -/

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open Matrix
open FormalRV.Framework.BaseCom

theorem ma_release_chan (dim I CB : Nat) (hd : 3*I+2 < dim) (hsd : CB < dim)
    (hne : CB ≠ 3*I+2) (h : BasisFn) (hh : h CB = false) :
    c_eval (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat)))) (pureOf dim h)
      = bandMix dim CB 1 (relA (3*I+2) h) := by
  have hm := mxInto_chan_mixture dim (3*I+2) CB hd hsd (Ne.symm hne) (mlrFix dim I)
    (fun z g => mlrFix_fixes dim I (by omega) z g) h hh
  refine Eq.trans hm ?_
  show _ = ((1:ℂ)/2) • (pureOf dim (relA (3*I+2) h)
      + pureOf dim (update (relA (3*I+2) h) (CB+0) true))
  rw [Nat.add_zero, smul_add]
  exact add_comm _ _

/-! ## P4 the BaseCom-level mixture ledger -/

def MxLC (dim base k : Nat) (C : BaseCom dim) (F : BasisFn → BasisFn) : Prop :=
  ∀ f : BasisFn, (∀ i, i < k → f (base + i) = false) →
    c_eval C (pureOf dim f) = bandMix dim base k (F f)

theorem MxLC_seq' {dim : Nat} (Bw base m k N : Nat) (A B : BaseCom dim)
    (Fa Fb : BasisFn → BasisFn) (hBw : Bw ≤ base) (hN : m + k = N)
    (ha : MxLC dim base m A Fa) (hb : MxLC dim (base+m) k B Fb)
    (hFa : Frames Bw Fa) (hFb : Frames Bw Fb) :
    MxLC dim base N (Com.useq A B) (fun f => Fb (Fa f)) := by
  subst hN
  intro f hf
  show c_eval B (c_eval A (pureOf dim f)) = _
  rw [ha f (fun i hi => hf i (by omega))]
  exact MxL_push' Bw (base+m) k B Fb (fun h hh => hb h hh) hFb m base rfl hBw (Fa f)
    (fun i hi => by
      rw [Frames_fixes hFa f (base+m+i) (by omega),
        show base+m+i = base+(m+i) from by omega]
      exact hf (m+i) (by omega))

theorem MxLC_pure_seq {dim : Nat} (Bw base m : Nat) (A B : BaseCom dim)
    (Fa Fb : BasisFn → BasisFn) (hBw : Bw ≤ base)
    (ha : ∀ f, c_eval A (pureOf dim f) = pureOf dim (Fa f))
    (hb : MxLC dim base m B Fb) (hFa : Frames Bw Fa) :
    MxLC dim base m (Com.useq A B) (fun f => Fb (Fa f)) := by
  intro f hf
  show c_eval B (c_eval A (pureOf dim f)) = _
  rw [ha f]
  exact hb (Fa f) (fun i hi => by
    rw [Frames_fixes hFa f (base+i) (by omega)]; exact hf i hi)

theorem MxLC_revLoop {dim : Nat} (cell : Nat → BaseCom dim) (cb J : Nat) (hcbn : 3*J+4 < cb)
    (hcell : ∀ k, k < J → MxLC dim (cb+1+k) 1 (cell k) (vMInt (J-k))) :
    ∀ m, m ≤ J → MxLC dim (cb+1) m
        ((List.range m).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) (vRevSeg J m) := by
  intro m
  induction m with
  | zero => intro _ f _; rfl
  | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact MxLC_seq' (dim := dim) cb (cb+1) m 1 (m+1) _ _ (vRevSeg J m) (vMInt (J-m))
        (by omega) rfl (ih (by omega)) (hcell m (by omega))
        (Frames_vRevSeg cb J (by omega) m) (Frames_vMInt cb (J-m) (by omega))

end FormalRV.QParamSpec.CorpusMeasAdder

/-! ## P5 the three CORPUS reverse cells, as `MxLC` entries -/

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open Matrix

noncomputable def maLastRevCom (dim I CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
    (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat))))

noncomputable def maIntRevCom (dim I CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
    (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat))))))

noncomputable def maFirstRevCom (dim CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT 2 4))
    (Com.useq (Com.embedU (BaseUCom.CNOT 2 3))
      (relCom dim 0 1 2 CB (-(Real.pi / (2:ℝ)^(0:Nat)))))

/-- one `CX` relabels a basis state. -/
theorem ma_cx_chan (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.CNOT a b) : BaseCom dim) (pureOf dim f)
      = pureOf dim (cxA a b f) := by
  show c_eval (Com.embedU (BaseUCom.CNOT a b)) (f_to_vec dim f * (f_to_vec dim f)ᴴ) = _
  rw [c_eval_cx_basis dim a b ha hb hab f]
  rfl

theorem MxLC_maLastRev (dim I CB : Nat) (hI : 1 ≤ I) (hd : 3*I+2 < dim) (hsd : CB < dim)
    (hcb : 3*I+2 < CB) :
    MxLC dim CB 1 (maLastRevCom dim I CB) (vMLast I) :=
  MxLC_pure_seq (dim := dim) CB CB 1 _ _
    (cxA (3*(I-1)+2) (3*I+2)) (relA (3*I+2)) (le_refl CB)
    (fun f => ma_cx_chan dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) f)
    (fun h hh => ma_release_chan dim I CB hd hsd (by omega) h
      (by have := hh 0 (by omega); simpa using this))
    (Frames_cxA CB (3*(I-1)+2) (3*I+2) (by omega) (by omega))

set_option maxHeartbeats 1000000 in
theorem MxLC_maIntRev (dim I CB : Nat) (hI : 1 ≤ I) (hd : 3*I+4 < dim) (hsd : CB < dim)
    (hcb : 3*I+4 < CB) :
    MxLC dim CB 1 (maIntRevCom dim I CB) (vMInt I) := by
  have h3 : MxLC dim CB 1
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat)))))
      (fun f => relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) f)) :=
    MxLC_pure_seq (dim := dim) CB CB 1
      (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
      (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat))))
      (cxA (3*(I-1)+2) (3*I+2)) (relA (3*I+2)) (le_refl CB)
      (fun f => ma_cx_chan dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) f)
      (fun h hh => ma_release_chan dim I CB (by omega) hsd (by omega) h
        (by have := hh 0 (by omega); simpa using this))
      (Frames_cxA CB (3*(I-1)+2) (3*I+2) (by omega) (by omega))
  have h2 : MxLC dim CB 1
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
        (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
          (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat))))))
      (fun f => relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) (cxA (3*I+2) (3*(I+1)) f))) :=
    MxLC_pure_seq (dim := dim) CB CB 1
      (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat)))))
      (cxA (3*I+2) (3*(I+1)))
      (fun f => relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) f)) (le_refl CB)
      (fun f => ma_cx_chan dim (3*I+2) (3*(I+1)) (by omega) (by omega) (by omega) f)
      h3 (Frames_cxA CB (3*I+2) (3*(I+1)) (by omega) (by omega))
  exact MxLC_pure_seq (dim := dim) CB CB 1
    (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
    (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
        (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:Nat))))))
    (cxA (3*I+2) (3*(I+1)+1))
    (fun f => relA (3*I+2) (cxA (3*(I-1)+2) (3*I+2) (cxA (3*I+2) (3*(I+1)) f))) (le_refl CB)
    (fun f => ma_cx_chan dim (3*I+2) (3*(I+1)+1) (by omega) (by omega) (by omega) f)
    h2 (Frames_cxA CB (3*I+2) (3*(I+1)+1) (by omega) (by omega))

set_option maxHeartbeats 1000000 in
theorem MxLC_maFirstRev (dim CB : Nat) (hd : 4 < dim) (hsd : CB < dim) (hcb : 4 < CB) :
    MxLC dim CB 1 (maFirstRevCom dim CB) vMFirst := by
  have h2 : MxLC dim CB 1
      (Com.useq (Com.embedU (BaseUCom.CNOT 2 3))
        (relCom dim 0 1 2 CB (-(Real.pi / (2:ℝ)^(0:Nat)))))
      (fun f => relA 2 (cxA 2 3 f)) :=
    MxLC_pure_seq (dim := dim) CB CB 1
      (Com.embedU (BaseUCom.CNOT 2 3))
      (relCom dim 0 1 2 CB (-(Real.pi / (2:ℝ)^(0:Nat))))
      (cxA 2 3) (relA 2) (le_refl CB)
      (fun f => ma_cx_chan dim 2 3 (by omega) (by omega) (by omega) f)
      (fun h hh => ma_release_chan dim 0 CB (by omega) hsd (by omega) h
        (by have := hh 0 (by omega); simpa using this))
      (Frames_cxA CB 2 3 (by omega) (by omega))
  exact MxLC_pure_seq (dim := dim) CB CB 1
    (Com.embedU (BaseUCom.CNOT 2 4))
    (Com.useq (Com.embedU (BaseUCom.CNOT 2 3))
      (relCom dim 0 1 2 CB (-(Real.pi / (2:ℝ)^(0:Nat)))))
    (cxA 2 4) (fun f => relA 2 (cxA 2 3 f)) (le_refl CB)
    (fun f => ma_cx_chan dim 2 4 (by omega) (by omega) (by omega) f)
    h2 (Frames_cxA CB 2 4 (by omega) (by omega))

end FormalRV.QParamSpec.CorpusMeasAdder

/-! ## P6 the COMPOSITE lowering of `gidneyMeasReverse`, and its `MxLC` -/

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open Matrix

noncomputable def maLastRevComAt (dim off I CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*(I-1)+2)) (off+(3*I+2))))
    (relCom dim (off+(3*I)) (off+(3*I+1)) (off+(3*I+2)) CB (-(Real.pi / (2:ℝ)^(0:Nat))))

noncomputable def maIntRevComAt (dim off I CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)+1))))
    (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*(I-1)+2)) (off+(3*I+2))))
        (relCom dim (off+(3*I)) (off+(3*I+1)) (off+(3*I+2)) CB (-(Real.pi / (2:ℝ)^(0:Nat))))))

noncomputable def maFirstRevComAt (dim off CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+4)))
    (Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+3)))
      (relCom dim (off+0) (off+1) (off+2) CB (-(Real.pi / (2:ℝ)^(0:Nat)))))

theorem maLastRevComAt_zero (dim I CB : Nat) :
    maLastRevComAt dim 0 I CB = maLastRevCom dim I CB := by
  simp only [maLastRevComAt, maLastRevCom, Nat.zero_add]

theorem maIntRevComAt_zero (dim I CB : Nat) :
    maIntRevComAt dim 0 I CB = maIntRevCom dim I CB := by
  simp only [maIntRevComAt, maIntRevCom, Nat.zero_add]

theorem maFirstRevComAt_zero (dim CB : Nat) :
    maFirstRevComAt dim 0 CB = maFirstRevCom dim CB := rfl

/-- ★★★ the whole reverse sweep, lowered — a leaf, a `for` at a SYMBOLIC trip count, a leaf. -/
theorem maRev_lower (dim off J CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 20 [("n", J+2), ("cb", CB)]
        (Circ.call "gidneyMeasReverse" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("n", J+2), ("cb", CB)] off
      = some (Com.useq (maLastRevComAt dim off (J+1) CB)
          (Com.useq ((List.range J).foldl
              (fun acc k => Com.useq acc (maIntRevComAt dim off (J-k) (CB+1+k))) Com.cskip)
            (maFirstRevComAt dim off (CB+J+1)))) := by
  have hA : (FormalRV.QParam.elabAt maGadgets [] 18 [("n", J+2), ("cb", CB)]
      (Circ.call "gidneyMeasLastRev"
        [(GExpr.var "n").sub (GExpr.lit 1), GExpr.var "cb"]
        (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim [("n", J+2), ("cb", CB)] off
      = some (maLastRevComAt dim off (J+1) CB) := rfl
  have hC : (FormalRV.QParam.elabAt maGadgets [] 17 [("n", J+2), ("cb", CB)]
      (Circ.call "gidneyMeasFirstRev"
        [((GExpr.var "cb").add (GExpr.var "n")).sub (GExpr.lit 1)]
        (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim [("n", J+2), ("cb", CB)] off
      = some (maFirstRevComAt dim off (CB+J+1)) := rfl
  have hB : (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt maGadgets [] 16 (("k", 0+k) :: [("n", J+2), ("cb", CB)])
          (Circ.call "gidneyMeasInteriorRev"
            [((GExpr.var "n").sub (GExpr.lit 2)).sub (GExpr.var "k"),
             ((GExpr.var "cb").add (GExpr.lit 1)).add (GExpr.var "k")]
            (MapExpr.gen (GExpr.var "#i")))) J).toBaseCom [] dim [("n", J+2), ("cb", CB)] off
      = some ((List.range J).foldl
          (fun acc k => Com.useq acc (maIntRevComAt dim off (J-k) (CB+1+k))) Com.cskip) := by
    refine toBaseCom_unrollAsc [] dim [("n", J+2), ("cb", CB)] off _ _ ?_ J
    intro k
    rw [Nat.zero_add]
    rfl
  show (match (FormalRV.QParam.elabAt maGadgets [] 18 [("n", J+2), ("cb", CB)]
                 (Circ.call "gidneyMeasLastRev"
                   [(GExpr.var "n").sub (GExpr.lit 1), GExpr.var "cb"]
                   (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim [("n", J+2), ("cb", CB)] off,
              (match (FormalRV.QParam.unrollAsc
                        (fun k => FormalRV.QParam.elabAt maGadgets [] 16
                          (("k", 0+k) :: [("n", J+2), ("cb", CB)])
                          (Circ.call "gidneyMeasInteriorRev"
                            [((GExpr.var "n").sub (GExpr.lit 2)).sub (GExpr.var "k"),
                             ((GExpr.var "cb").add (GExpr.lit 1)).add (GExpr.var "k")]
                            (MapExpr.gen (GExpr.var "#i")))) J).toBaseCom
                        [] dim [("n", J+2), ("cb", CB)] off,
                     (FormalRV.QParam.elabAt maGadgets [] 17 [("n", J+2), ("cb", CB)]
                       (Circ.call "gidneyMeasFirstRev"
                         [((GExpr.var "cb").add (GExpr.var "n")).sub (GExpr.lit 1)]
                         (MapExpr.gen (GExpr.var "#i")))).toBaseCom
                         [] dim [("n", J+2), ("cb", CB)] off with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [hA, hB, hC]

end FormalRV.QParamSpec.CorpusMeasAdder

/-! ## P7 the reverse sweep's MIXTURE, composed -/

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open Matrix

noncomputable def maRevCom (dim J CB : Nat) : BaseCom dim :=
  Com.useq (maLastRevComAt dim 0 (J+1) CB)
    (Com.useq ((List.range J).foldl
        (fun acc k => Com.useq acc (maIntRevComAt dim 0 (J-k) (CB+1+k))) Com.cskip)
      (maFirstRevComAt dim 0 (CB+J+1)))

theorem maRev_lower_zero (dim J CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 20 [("n", J+2), ("cb", CB)]
        (Circ.call "gidneyMeasReverse" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("n", J+2), ("cb", CB)] 0
      = some (maRevCom dim J CB) :=
  maRev_lower dim 0 J CB

theorem maRevCom_eq (dim J CB : Nat) :
    maRevCom dim J CB
      = Com.useq (maLastRevCom dim (J+1) CB)
          (Com.useq ((List.range J).foldl
              (fun acc k => Com.useq acc (maIntRevCom dim (J-k) (CB+1+k))) Com.cskip)
            (maFirstRevCom dim (CB+J+1))) := by
  simp only [maRevCom, maLastRevComAt_zero, maIntRevComAt_zero, maFirstRevComAt_zero]

set_option maxHeartbeats 1000000 in
theorem MxLC_maRev (dim J CB : Nat) (hdim : 3*J+6 ≤ dim) (hcbn : 3*J+6 ≤ CB)
    (hcbd : CB + (J+2) ≤ dim) :
    MxLC dim CB (J+2) (maRevCom dim J CB) (vRev J) := by
  rw [maRevCom_eq]
  have hloop : MxLC dim (CB+1) J
      ((List.range J).foldl
        (fun acc k => Com.useq acc (maIntRevCom dim (J-k) (CB+1+k))) Com.cskip)
      (vRevSeg J J) :=
    MxLC_revLoop (dim := dim) (fun k => maIntRevCom dim (J-k) (CB+1+k)) CB J (by omega)
      (fun k hk => MxLC_maIntRev dim (J-k) (CB+1+k) (by omega) (by omega) (by omega) (by omega))
      J (le_refl J)
  have hfr : MxLC dim (CB+1+J) 1 (maFirstRevCom dim (CB+J+1)) vMFirst := by
    rw [show CB+J+1 = CB+1+J from by omega]
    exact MxLC_maFirstRev dim (CB+1+J) (by omega) (by omega) (by omega)
  have htail : MxLC dim (CB+1) (J+1)
      (Com.useq ((List.range J).foldl
          (fun acc k => Com.useq acc (maIntRevCom dim (J-k) (CB+1+k))) Com.cskip)
        (maFirstRevCom dim (CB+J+1)))
      (fun f => vMFirst (vRevSeg J J f)) :=
    MxLC_seq' (dim := dim) CB (CB+1) J 1 (J+1) _ _ (vRevSeg J J) vMFirst
      (by omega) rfl hloop hfr
      (Frames_vRevSeg CB J (by omega) J) (Frames_vMFirst CB (by omega))
  exact MxLC_seq' (dim := dim) CB CB 1 (J+1) (J+2) _ _
    (vMLast (J+1)) (fun f => vMFirst (vRevSeg J J f)) (le_refl CB) (by omega)
    (MxLC_maLastRev dim (J+1) CB (by omega) (by omega) (by omega) (by omega))
    htail
    (Frames_vMLast CB (J+1) (by omega))
    (Frames_comp CB (vRevSeg J J) vMFirst
      (Frames_vRevSeg CB J (by omega) J) (Frames_vMFirst CB (by omega)))

end FormalRV.QParamSpec.CorpusMeasAdder

/-! ## P8 ROW (a) — `gidneyMeasReverse` -/

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open Matrix

theorem gidneyMeasReverse_binders : maGidneyMeasReverseReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.mul (.lit 3) (.var "n"))))] := rfl

theorem gidneyMeasReverse_assumes : maGidneyMeasReverseReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.mul (.lit 3) (.var "n")))) } := rfl

theorem gidneyMeasReverse_ensures : maGidneyMeasReverseReq.ensures
    = some { ket := .w (.ketE
        (.app "vMFirst"
          [.app "vRevSeg"
            [SExpr.sub (.var "n") (.lit 2), SExpr.sub (.var "n") (.lit 2),
             .app "vMLast" [SExpr.sub (.var "n") (.lit 1), .var "x"]]])
        (.range .q (.lit 0) (SExpr.mul (.lit 3) (.var "n")))) } := rfl

set_option maxHeartbeats 2000000 in
theorem gidneyMeasReverse_correct (F : Nat) (c : Ctx) (dim J CB : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ))
    (hdim : 3*J+6 ≤ dim) (hcbn : 3*J+6 ≤ CB) (hcbd : CB + (J+2) ≤ dim) :
    specTriple maGidneyMeasReverseReq maDefs (F + 2*J + 10) c dim (maRevCom dim J CB) := by
  refine specTriple_of_basis_mixture maGidneyMeasReverseReq maDefs (F + 2*J + 10) c dim _ _ _
    gidneyMeasReverse_assumes gidneyMeasReverse_ensures rfl ?_
  rw [gidneyMeasReverse_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  have hln : cc.lookupVar "n" = ((J+2 : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvn : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "n") = ((J+2 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hln
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hW : ∀ f, SExpr.evalF maDefs f cc (SExpr.mul (.lit 3) (.var "n"))
      = ((3*(J+2) : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 3 (J+2) (valN_lit _ _ _ _) (hvn f)
  have hn1 : ∀ f, SExpr.evalF maDefs f cc (SExpr.sub (.var "n") (.lit 1))
      = ((J+1 : Nat) : ℂ) := by
    intro f
    have h := valN_sub maDefs f cc _ _ (J+2) 1 (hvn f) (valN_lit _ _ _ _) (by omega)
    simpa using h
  have hn2 : ∀ f, SExpr.evalF maDefs f cc (SExpr.sub (.var "n") (.lit 2))
      = ((J : Nat) : ℂ) := by
    intro f
    have h := valN_sub maDefs f cc _ _ (J+2) 2 (hvn f) (valN_lit _ _ _ _) (by omega)
    simpa using h
  -- the `ensures` VALUE, three `define` levels deep
  have hlast : SExpr.evalF maDefs (F+2*J+8) cc
      (SExpr.app "vMLast" [SExpr.sub (.var "n") (.lit 1), .var "x"])
      = ((vMLastNat (J+1) jx : Nat) : ℂ) := by
    have e : F+2*J+8 = (F+2*J+2) + 6 := by omega
    rw [e]
    exact ma_vMLast_value (F+2*J+2) cc _ _ (J+1) jx (hn1 _) (hvx _) (by omega)
  have hseg : SExpr.evalF maDefs (F+2*J+9) cc
      (SExpr.app "vRevSeg" [SExpr.sub (.var "n") (.lit 2), SExpr.sub (.var "n") (.lit 2),
        SExpr.app "vMLast" [SExpr.sub (.var "n") (.lit 1), .var "x"]])
      = ((vRevSegNat J J (vMLastNat (J+1) jx) : Nat) : ℂ) :=
    ma_vRevSeg_value J (vMLastNat (J+1) jx) J F cc _ _ _ (le_refl J) hn2 hn2 hlast
  have hvalue : SExpr.evalF maDefs (F+2*J+10) cc
      (SExpr.app "vMFirst"
        [SExpr.app "vRevSeg" [SExpr.sub (.var "n") (.lit 2), SExpr.sub (.var "n") (.lit 2),
          SExpr.app "vMLast" [SExpr.sub (.var "n") (.lit 1), .var "x"]]])
      = ((vMFirstNat (vRevSegNat J J (vMLastNat (J+1) jx)) : Nat) : ℂ) := by
    have e : F+2*J+10 = (F+2*J+3) + 7 := by omega
    rw [e]
    refine ma_vMFirst_value (F+2*J+3) cc _ _ ?_
    have e2 : F+2*J+3+6 = F+2*J+9 := by omega
    rw [e2]; exact hseg
  -- the input band write, and the composite action ON it
  have hbasis : basisOf maDefs (F+2*J+10) cc
      (Writer.ketE (SExpr.var "x")
        (Band.range Space.q (SExpr.lit 0) (SExpr.mul (.lit 3) (.var "n"))))
      (fun _ => false) = writeBits (List.range (3*(J+2))) jx (fun _ => false) := by
    simp only [basisOf, wires_range_zero maDefs (F+2*J+10) cc _ (3*(J+2)) (hW _),
      valN_toN (hvx _)]
  have hband : vRev J (writeBits (List.range (3*(J+2))) jx (fun _ => false))
      = writeBits (List.range (3*(J+2)))
          (vMFirstNat (vRevSegNat J J (vMLastNat (J+1) jx))) (fun _ => false) := by
    show vMFirst (vRevSeg J J (vMLast (J+1) _)) = _
    rw [vMLast_band (3*(J+2)) (J+1) jx (by omega),
      vRevSeg_band (3*(J+2)) J (by omega) J _,
      vMFirst_band (3*(J+2)) _ (by omega)]
  refine ⟨bandMix dim CB (J+2) (vRev J (writeBits (List.range (3*(J+2))) jx (fun _ => false))),
    bandMix_conjT dim CB (J+2) _, ?_, ?_⟩
  · refine bandMix_support dim CB _ (J+2) _ ?_
    intro h hh
    refine writer_proj_support maDefs (F+2*J+10) cc dim _ rfl h ?_
    intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F+2*J+10) cc _ _ (3*(J+2))
      (vMFirstNat (vRevSegNat J J (vMLastNat (J+1) jx))) (hW _) hvalue p hp
    refine ⟨by omega, ?_⟩
    rw [hh p.1 (by omega), hband, writeBits_range, if_pos hlt]
    exact hval.symm
  · rw [hbasis]
    exact MxLC_maRev dim J CB (by omega) (by omega) (by omega) _
      (fun i hi => by rw [writeBits_range, if_neg (by omega)])

/-- ★★★★★★ **THE TWO HALVES MEET** — the circuit is the CORPUS's own lowering. -/
theorem gidneyMeasReverse_meets_its_spec (F : Nat) (c : Ctx) (dim J CB : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ))
    (hdim : 3*J+6 ≤ dim) (hcbn : 3*J+6 ≤ CB) (hcbd : CB + (J+2) ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 20 [("n", J+2), ("cb", CB)]
            (Circ.call "gidneyMeasReverse" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
              [] dim [("n", J+2), ("cb", CB)] 0 = some C) :
    specTriple maGidneyMeasReverseReq maDefs (F + 2*J + 10) c dim C := by
  rw [maRev_lower_zero] at hC
  cases hC
  exact gidneyMeasReverse_correct F c dim J CB hNc hdim hcbn hcbd

/-- ⚠⚠ **ANTI-VACUITY.**  `2 ≤ n`, `3*n ≤ dim`, `cb + n ≤ dim`, `3*n ≤ cb` and `hC` are ALL
    discharged together at the SMALLEST point the `requires` admits — `n = 2`, `cb = 6`,
    `dim = 8` — and `hC` is SUPPLIED by the corpus's own lowering, not assumed. -/
theorem gidneyMeasReverse_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt maGadgets [] 20 [("n", 0+2), ("cb", 6)]
          (Circ.call "gidneyMeasReverse" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
            [] 8 [("n", 0+2), ("cb", 6)] 0 = some C
      ∧ specTriple maGidneyMeasReverseReq maDefs (F + 2*0 + 10)
          { vars := [("n", ((2 : Nat) : ℂ))] } 8 C :=
  ⟨_, maRev_lower_zero 8 0 6,
    gidneyMeasReverse_meets_its_spec F { vars := [("n", ((2 : Nat) : ℂ))] } 8 0 6
      rfl (by omega) (by omega) (by omega) _ (maRev_lower_zero 8 0 6)⟩

/-- ⚠⚠ …AND THE WITNESS POINT IS ADMITTED BY THE PARSED `requires` ITSELF. -/
theorem gidneyMeasReverse_requires_is_satisfiable (F : Nat) :
    maGidneyMeasReverseReq.pre maDefs (F + 2*0 + 10)
      { vars := [("dim", ((8:Nat) : ℂ)), ("n", ((2:Nat) : ℂ)), ("cb", ((6:Nat) : ℂ))] } := by
  intro j _hj
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [SProp'.holds, CmpOp.rel, SExpr.evalF, Ctx.lookupVar, Ctx.withVar, toI] <;>
    norm_num

#print axioms gidneyMeasReverse_correct
#print axioms gidneyMeasReverse_meets_its_spec
#print axioms gidneyMeasReverse_row_is_satisfiable

end FormalRV.QParamSpec.CorpusMeasAdder

/-! ## P9 `vAll` AS A VALUE — the last `define` with no `*Nat` companion -/

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open Matrix

/-- ⚠⚠ **`ma_vCas_value` IS UNUSABLE INSIDE `vAll`** — its `Xe` hypothesis is `∀ f`, and
    `SExpr.evalF`'s zero-fuel arm sends every `.app` to `0`, so `∀ f` FORCES `x = 0` the moment
    `Xe` is an application.  `vAll` puts `vLast[j+1, vFwd[j,x]]` in exactly that slot.  This is the
    SINGLE-FUEL restatement, at the one fuel the proof actually consumes. -/
theorem ma_vCas_value1 (x : Nat) :
    ∀ (m F : Nat) (c : Ctx) (Me Xe : SExpr),
      (∀ f, SExpr.evalF maDefs f c Me = (m : ℂ)) →
      SExpr.evalF maDefs (F + 2*m + 4) c Xe = (x : ℂ) →
      SExpr.evalF maDefs (F + (2*m+5)) c (SExpr.app "vCas" [Me, Xe])
        = ((vCasNat m x : Nat) : ℂ) := by
  intro m
  induction m with
  | zero =>
      intro F c Me Xe hM hX
      have hf : F + (2*0+5) = (F+4) + 1 := by omega
      have hX2 : SExpr.evalF maDefs (F+4) c Xe = (x : ℂ) := by
        have e : F + 2*0 + 4 = F + 4 := by omega
        rwa [e] at hX
      rw [hf, ma_vCas_unfold (F+4) c Me Xe, hM (F+4), hX2]
      set c2 : Ctx := { c with vars := [("m", ((0:Nat):ℂ)), ("x", ((x:Nat):ℂ))] ++ c.vars } with hc2
      refine valN_iteCmp_eq maDefs (F+4) c2 _ _ _ _ 0 0 (vCasNat 0 x)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact valN_var _ _ _ _ _ rfl
      · intro hne; exact absurd rfl hne
  | succ M ih =>
      intro F c Me Xe hM hX
      have hf : F + (2*(M+1)+5) = (F + (2*M+6)) + 1 := by omega
      have hX2 : SExpr.evalF maDefs (F + (2*M+6)) c Xe = (x : ℂ) := by
        have e : F + 2*(M+1) + 4 = F + (2*M+6) := by omega
        rwa [e] at hX
      rw [hf, ma_vCas_unfold (F + (2*M+6)) c Me Xe, hM (F + (2*M+6)), hX2]
      set c2 : Ctx := { c with vars := [("m", ((M+1:Nat):ℂ)), ("x", ((x:Nat):ℂ))] ++ c.vars }
        with hc2
      have hvm : ∀ f, SExpr.evalF maDefs f c2 (SExpr.var "m") = ((M+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF maDefs f c2 (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF maDefs f c2 (SExpr.sub (.var "m") (.lit 1)) = ((M:Nat):ℂ) := by
        intro f
        have h := valN_sub maDefs f c2 (.var "m") (.lit 1) (M+1) 1 (hvm f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hu : ∀ f, SExpr.evalF maDefs f c2
          (SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1))) = ((3*M:Nat):ℂ) :=
        fun f => valN_mul _ _ _ _ _ 3 M (valN_lit _ _ _ _) (hpred f)
      have hw : ∀ f, SExpr.evalF maDefs f c2
          (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1))) (.lit 1))
          = ((3*M+1:Nat):ℂ) :=
        fun f => valN_add _ _ _ _ _ (3*M) 1 (hu f) (valN_lit _ _ _ _)
      have hrec : SExpr.evalF maDefs ((F + (2*M+2)) + 3) c2
          (SExpr.app "vCas" [SExpr.sub (.var "m") (.lit 1), .var "x"])
          = ((vCasNat M x : Nat) : ℂ) := by
        have e : (F + (2*M+2)) + 3 = F + (2*M+5) := by omega
        rw [e]
        exact ih F c2 _ _ hpred (hvx _)
      have hstep : SExpr.evalF maDefs (F + (2*M+6)) c2
          (SExpr.app "cxV"
            [SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1)),
             SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1))) (.lit 1),
             SExpr.app "vCas" [SExpr.sub (.var "m") (.lit 1), .var "x"]])
          = ((cxNat (3*M) (3*M+1) (vCasNat M x) : Nat) : ℂ) := by
        have e : F + (2*M+6) = (F + (2*M+2)) + 4 := by omega
        rw [e]
        exact ma_cxV_value (F + (2*M+2)) c2 _ _ _ (3*M) (3*M+1) (vCasNat M x)
          (hu _) (hw _) hrec
      refine valN_iteCmp_eq maDefs (F + (2*M+6)) c2 _ _ _ _ (M+1) 0 (vCasNat (M+1) x)
        (hvm _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _; exact hstep

/-- the Nat reading of the file's `vAll`. -/
def vAllNat (J x : Nat) : Nat :=
  vMFirstNat (vRevSegNat J J (vMLastNat (J+1) (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J x)))))

abbrev vAllBody : SExpr :=
  SExpr.app "vMFirst"
    [SExpr.app "vRevSeg"
      [.var "j", .var "j",
       SExpr.app "vMLast"
         [SExpr.add (.var "j") (.lit 1),
          SExpr.app "vCas"
            [SExpr.add (.var "j") (.lit 2),
             SExpr.app "vLast"
               [SExpr.add (.var "j") (.lit 1),
                SExpr.app "vFwd" [.var "j", .var "x"]]]]]]

theorem vAll_lookup : maDefs.find? (fun p => p.1 == "vAll")
    = some ("vAll", { params := ["j","x"], body := vAllBody }) := rfl

theorem ma_vAll_unfold (F : Nat) (c : Ctx) (Je Xe : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vAll" [Je, Xe])
      = SExpr.evalF maDefs F
          { c with vars := [("j", SExpr.evalF maDefs F c Je),
                            ("x", SExpr.evalF maDefs F c Xe)] ++ c.vars }
          vAllBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vAll_lookup]
  rfl

set_option maxHeartbeats 1000000 in
theorem ma_vAll_value (F : Nat) (c : Ctx) (Je Xe : SExpr) (J x : Nat)
    (hJ : SExpr.evalF maDefs (F + 2*J + 13) c Je = (J : ℂ))
    (hx : SExpr.evalF maDefs (F + 2*J + 13) c Xe = (x : ℂ)) :
    SExpr.evalF maDefs (F + 2*J + 14) c (SExpr.app "vAll" [Je, Xe])
      = ((vAllNat J x : Nat) : ℂ) := by
  have e : F + 2*J + 14 = (F + 2*J + 13) + 1 := by omega
  rw [e, ma_vAll_unfold (F + 2*J + 13) c Je Xe, hJ, hx]
  set c2 : Ctx := { c with vars := [("j", (J:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc2
  have hvj : ∀ f, SExpr.evalF maDefs f c2 (SExpr.var "j") = (J : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c2 (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hj1 : ∀ f, SExpr.evalF maDefs f c2 (SExpr.add (.var "j") (.lit 1)) = ((J+1 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ J 1 (hvj f) (valN_lit _ _ _ _)
  have hj2 : ∀ f, SExpr.evalF maDefs f c2 (SExpr.add (.var "j") (.lit 2)) = ((J+2 : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ J 2 (hvj f) (valN_lit _ _ _ _)
  have hfwd : SExpr.evalF maDefs (F + 2*J + 8) c2 (SExpr.app "vFwd" [.var "j", .var "x"])
      = ((vFwdNat J x : Nat) : ℂ) := by
    have e1 : F + 2*J + 8 = F + (2*J+8) := by omega
    rw [e1]
    exact ma_vFwd_value x J F c2 _ _ hvj hvx
  have hlast : SExpr.evalF maDefs (F + 2*J + 9) c2
      (SExpr.app "vLast" [SExpr.add (.var "j") (.lit 1),
        SExpr.app "vFwd" [.var "j", .var "x"]])
      = ((vLastNat (J+1) (vFwdNat J x) : Nat) : ℂ) := by
    have e1 : F + 2*J + 9 = (F + 2*J + 3) + 6 := by omega
    rw [e1]
    refine ma_vLast_value (F + 2*J + 3) c2 _ _ (J+1) (vFwdNat J x) ?_ ?_ (by omega)
    · have e2 : F + 2*J + 3 + 5 = F + 2*J + 8 := by omega
      rw [e2]; exact hj1 _
    · have e2 : F + 2*J + 3 + 5 = F + 2*J + 8 := by omega
      rw [e2]; exact hfwd
  have hcas : SExpr.evalF maDefs (F + 2*J + 10) c2
      (SExpr.app "vCas" [SExpr.add (.var "j") (.lit 2),
        SExpr.app "vLast" [SExpr.add (.var "j") (.lit 1),
          SExpr.app "vFwd" [.var "j", .var "x"]]])
      = ((vCasNat (J+2) (vLastNat (J+1) (vFwdNat J x)) : Nat) : ℂ) := by
    have e1 : F + 2*J + 10 = (F+1) + (2*(J+2)+5) := by omega
    rw [e1]
    refine ma_vCas_value1 (vLastNat (J+1) (vFwdNat J x)) (J+2) (F+1) c2 _ _ hj2 ?_
    have e2 : F + 1 + 2*(J+2) + 4 = F + 2*J + 9 := by omega
    rw [e2]; exact hlast
  have hmlast : SExpr.evalF maDefs (F + 2*J + 11) c2
      (SExpr.app "vMLast" [SExpr.add (.var "j") (.lit 1),
        SExpr.app "vCas" [SExpr.add (.var "j") (.lit 2),
          SExpr.app "vLast" [SExpr.add (.var "j") (.lit 1),
            SExpr.app "vFwd" [.var "j", .var "x"]]]])
      = ((vMLastNat (J+1) (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J x))) : Nat) : ℂ) := by
    have e1 : F + 2*J + 11 = (F + 2*J + 5) + 6 := by omega
    rw [e1]
    refine ma_vMLast_value (F + 2*J + 5) c2 _ _ (J+1)
      (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J x))) ?_ ?_ (by omega)
    · have e2 : F + 2*J + 5 + 5 = F + 2*J + 10 := by omega
      rw [e2]; exact hj1 _
    · have e2 : F + 2*J + 5 + 5 = F + 2*J + 10 := by omega
      rw [e2]; exact hcas
  have hseg : SExpr.evalF maDefs (F + 2*J + 12) c2
      (SExpr.app "vRevSeg" [.var "j", .var "j",
        SExpr.app "vMLast" [SExpr.add (.var "j") (.lit 1),
          SExpr.app "vCas" [SExpr.add (.var "j") (.lit 2),
            SExpr.app "vLast" [SExpr.add (.var "j") (.lit 1),
              SExpr.app "vFwd" [.var "j", .var "x"]]]]])
      = ((vRevSegNat J J (vMLastNat (J+1)
            (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J x)))) : Nat) : ℂ) := by
    have e1 : F + 2*J + 12 = (F+3) + 2*J + 9 := by omega
    rw [e1]
    refine ma_vRevSeg_value J _ J (F+3) c2 _ _ _ (le_refl J) hvj hvj ?_
    have e2 : F + 3 + 2*J + 8 = F + 2*J + 11 := by omega
    rw [e2]; exact hmlast
  have e1 : F + 2*J + 13 = (F + 2*J + 6) + 7 := by omega
  rw [e1]
  refine ma_vMFirst_value (F + 2*J + 6) c2 _ _ ?_
  have e2 : F + 2*J + 6 + 6 = F + 2*J + 12 := by omega
  rw [e2]; exact hseg

end FormalRV.QParamSpec.CorpusMeasAdder

/-! ## P10 the COMPOSITE lowering of `gidneyAddMeasured` -/

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open Matrix

noncomputable def maFwdCom (dim off J : Nat) : BaseCom dim :=
  Com.useq ((List.range (J+1)).foldl (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip)
    (glCell dim off (J+1))

noncomputable def maCasCom (dim off N : Nat) : BaseCom dim :=
  (List.range N).foldl
    (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (off+3*k) (off+(3*k+1))))) Com.cskip

noncomputable def maRevComAt (dim off J CB : Nat) : BaseCom dim :=
  Com.useq (maLastRevComAt dim off (J+1) CB)
    (Com.useq ((List.range J).foldl
        (fun acc k => Com.useq acc (maIntRevComAt dim off (J-k) (CB+1+k))) Com.cskip)
      (maFirstRevComAt dim off (CB+J+1)))

/-- the reverse sweep again, at the fuel and argument spelling the COMPOSITE supplies. -/
theorem maRev_lower21 (dim off J CB : Nat) (eenv : VarEnv) :
    (FormalRV.QParam.elabAt maGadgets [] 21 eenv
        (Circ.call "gidneyMeasReverse" [GExpr.lit (J+2), GExpr.lit CB] MapExpr.idM)).toBaseCom
          [] dim eenv off
      = some (maRevComAt dim off J CB) := by
  have hA : (FormalRV.QParam.elabAt maGadgets [] 19 eenv
      (Circ.call "gidneyMeasLastRev"
        [GExpr.lit (J+1), GExpr.lit CB] MapExpr.idM)).toBaseCom
        [] dim eenv off
      = some (maLastRevComAt dim off (J+1) CB) := rfl
  have hC : (FormalRV.QParam.elabAt maGadgets [] 18 eenv
      (Circ.call "gidneyMeasFirstRev" [GExpr.lit (CB+J+1)] MapExpr.idM)).toBaseCom
        [] dim eenv off
      = some (maFirstRevComAt dim off (CB+J+1)) := rfl
  have hB : (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt maGadgets [] 17 (("k", 0+k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [((GExpr.lit (J+2)).sub (GExpr.lit 2)).sub (GExpr.var "k"),
             ((GExpr.lit CB).add (GExpr.lit 1)).add (GExpr.var "k")]
            MapExpr.idM)) J).toBaseCom [] dim eenv off
      = some ((List.range J).foldl
          (fun acc k => Com.useq acc (maIntRevComAt dim off (J-k) (CB+1+k))) Com.cskip) := by
    refine toBaseCom_unrollAsc [] dim eenv off _ _ ?_ J
    intro k
    rw [Nat.zero_add]
    rfl
  show (match (FormalRV.QParam.elabAt maGadgets [] 19 eenv
                 (Circ.call "gidneyMeasLastRev"
                   [GExpr.lit (J+1), GExpr.lit CB]
                   MapExpr.idM)).toBaseCom [] dim eenv off,
              (match (FormalRV.QParam.unrollAsc
                        (fun k => FormalRV.QParam.elabAt maGadgets [] 17
                          (("k", 0+k) :: eenv)
                          (Circ.call "gidneyMeasInteriorRev"
                            [((GExpr.lit (J+2)).sub (GExpr.lit 2)).sub (GExpr.var "k"),
                             ((GExpr.lit CB).add (GExpr.lit 1)).add (GExpr.var "k")]
                            MapExpr.idM)) J).toBaseCom
                        [] dim eenv off,
                     (FormalRV.QParam.elabAt maGadgets [] 18 eenv
                       (Circ.call "gidneyMeasFirstRev"
                         [GExpr.lit (CB+J+1)]
                         MapExpr.idM)).toBaseCom
                         [] dim eenv off with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [hA, hB, hC]
  rfl

theorem maFwd_lower22 (dim off J CB : Nat) (eenv : VarEnv) :
    (FormalRV.QParam.elabAt maGadgets [] 22 eenv
        (Circ.call "gidneyForward" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
          [] dim eenv off
      = some (maFwdCom dim off J) := by
  have hA : (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt maGadgets [] 18
          (("i", 0+k) :: eenv)
          (Circ.ite (GPred.nonzero (GExpr.var "i"))
            (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)
            (Circ.call "gidneyFirst" [] MapExpr.idM))) (J+1)).toBaseCom
          [] dim eenv off
      = some ((List.range (J+1)).foldl
                (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip) := by
    refine toBaseCom_unrollAsc [] dim eenv off _ _ ?_ (J+1)
    intro k
    rw [Nat.zero_add]
    cases k with
    | zero => rfl
    | succ K => rfl
  have hB : (FormalRV.QParam.elabAt maGadgets [] 20 eenv
        (Circ.call "gidneyLast" [GExpr.lit (J+1)] MapExpr.idM)).toBaseCom
          [] dim eenv off
      = some (glCell dim off (J+1)) := rfl
  show (match (FormalRV.QParam.unrollAsc
                (fun k => FormalRV.QParam.elabAt maGadgets [] 18
                  (("i", 0+k) :: eenv)
                  (Circ.ite (GPred.nonzero (GExpr.var "i"))
                    (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)
                    (Circ.call "gidneyFirst" [] MapExpr.idM))) (J+1)).toBaseCom
                  [] dim eenv off,
              (FormalRV.QParam.elabAt maGadgets [] 20 eenv
                (Circ.call "gidneyLast" [GExpr.lit (J+1)] MapExpr.idM)).toBaseCom
                  [] dim eenv off with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [hA, hB]
  rfl

theorem maCas_lower21 (dim off J CB : Nat) (eenv : VarEnv) :
    (FormalRV.QParam.elabAt maGadgets [] 21 eenv
        (Circ.call "finalCxCascade" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
          [] dim eenv off
      = some (maCasCom dim off (J+2)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.CX (GExpr.lit (3*(0+k))) (GExpr.lit (3*(0+k)+1))) (J+2)).toBaseCom
        [] dim eenv off = _
  refine toBaseCom_unrollAsc [] dim eenv off _ _ ?_ (J+2)
  intro k
  show some (Com.embedU (BaseUCom.CNOT (off+3*(0+k)) (off+(3*(0+k)+1)))) = _
  rw [Nat.zero_add]

theorem maAdd_lower (dim off J CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 24 [("n", J+2), ("cb", CB)]
        (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("n", J+2), ("cb", CB)] off
      = some (Com.useq (maFwdCom dim off J)
          (Com.useq (maCasCom dim off (J+2)) (maRevComAt dim off J CB))) := by
  show (match (FormalRV.QParam.elabAt maGadgets [] 22 [("n", J+2), ("cb", CB)]
                 (Circ.call "gidneyForward" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
                   [] dim [("n", J+2), ("cb", CB)] off,
              (match (FormalRV.QParam.elabAt maGadgets [] 21 [("n", J+2), ("cb", CB)]
                       (Circ.call "finalCxCascade" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
                         [] dim [("n", J+2), ("cb", CB)] off,
                     (FormalRV.QParam.elabAt maGadgets [] 21 [("n", J+2), ("cb", CB)]
                       (Circ.call "gidneyMeasReverse"
                         [GExpr.lit (J+2), GExpr.lit CB] MapExpr.idM)).toBaseCom
                         [] dim [("n", J+2), ("cb", CB)] off with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [maFwd_lower22 dim off J CB [("n", J+2), ("cb", CB)],
    maCas_lower21 dim off J CB [("n", J+2), ("cb", CB)],
    maRev_lower21 dim off J CB [("n", J+2), ("cb", CB)]]

end FormalRV.QParamSpec.CorpusMeasAdder

/-! ## P11 ROW (b) — `gidneyAddMeasured` -/

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open Matrix

noncomputable def maCasCom0 (dim N : Nat) : BaseCom dim :=
  (List.range N).foldl
    (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (3*k) (3*k+1)))) Com.cskip

theorem maCasCom_zero (dim N : Nat) : maCasCom dim 0 N = maCasCom0 dim N := by
  simp only [maCasCom, maCasCom0, Nat.zero_add]

theorem maRevComAt_zero (dim J CB : Nat) : maRevComAt dim 0 J CB = maRevCom dim J CB := rfl

/-- the final `CX` cascade on a contiguous band IS `vCasNat` on the value, at ANY band width the
    cells fit in.  ⚠ the lane's `vCas_fold_eq` is pinned to `3*n-1`; this row needs `3*n`. -/
theorem vCas_fold_W (W jx : Nat) : ∀ m, 3*m ≤ W →
    (List.range m).foldl (fun g k => cxAct (3*k) (3*k+1) g)
        (writeBits (List.range W) jx (fun _ => false))
      = writeBits (List.range W) (vCasNat m jx) (fun _ => false) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        cxAct_band W (3*M) (3*M+1) (vCasNat M jx) (by omega) (by omega)]
      rfl

theorem vRev_band (W J v : Nat) (h : 3*J+6 ≤ W) :
    vRev J (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W)
          (vMFirstNat (vRevSegNat J J (vMLastNat (J+1) v))) (fun _ => false) := by
  show vMFirst (vRevSeg J J (vMLast (J+1) _)) = _
  rw [vMLast_band W (J+1) v (by omega), vRevSeg_band W J (by omega) J _,
    vMFirst_band W _ (by omega)]

/-- the measurement-free prefix, ON THE BAND: `gidneyForward ⨾ finalCxCascade` carries the band
    write of `x` to the band write of `vCas(n, vLast(n-1, vFwd(n-2, x)))`. -/
theorem maPrefix_chan (dim J jx : Nat) (hdim : 3*J+6 ≤ dim) :
    c_eval (Com.useq (maFwdCom dim 0 J) (maCasCom0 dim (J+2)))
        (pureOf dim (writeBits (List.range (3*(J+2))) jx (fun _ => false)))
      = pureOf dim (writeBits (List.range (3*(J+2)))
          (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J jx))) (fun _ => false)) := by
  have hfwd : c_eval (maFwdCom dim 0 J)
      (pureOf dim (writeBits (List.range (3*(J+2))) jx (fun _ => false)))
      = pureOf dim (writeBits (List.range (3*(J+2)))
          (vLastNat (J+1) (vFwdNat J jx)) (fun _ => false)) := by
    have hloop := c_eval_loop_basis (dim := dim) (fpCell dim 0) fpAct (List.range (J+1))
      (fun k hk f => by
        have hkM := List.mem_range.mp hk
        cases k with
        | zero => exact fpCell_zero_basis dim (by omega) f
        | succ K => exact fpCell_succ_basis dim K (by omega) f)
      (writeBits (List.range (3*(J+2))) jx (fun _ => false))
    show c_eval (glCell dim 0 (J+1)) (c_eval _ (pureOf dim _)) = _
    rw [hloop, vFwd_fold_eq (3*(J+2)) jx J (by omega),
      glCell_basis dim (J+1) (by omega) (by omega) _]
    exact congrArg (pureOf dim) (vLastAct_band (3*(J+2)) (J+1) (vFwdNat J jx) (by omega) (by omega))
  show c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J) (pureOf dim _)) = _
  rw [hfwd]
  have hloop := c_eval_loop_basis (dim := dim)
    (fun k => Com.embedU (BaseUCom.CNOT (3*k) (3*k+1)))
    (fun k g => cxAct (3*k) (3*k+1) g) (List.range (J+2))
    (fun k hk f => by
      have hkM := List.mem_range.mp hk
      exact ma_cx_chan dim (3*k) (3*k+1) (by omega) (by omega) (by omega) f)
    (writeBits (List.range (3*(J+2))) (vLastNat (J+1) (vFwdNat J jx)) (fun _ => false))
  show c_eval (maCasCom0 dim (J+2)) (pureOf dim _) = _
  simp only [maCasCom0]
  rw [hloop, vCas_fold_W (3*(J+2)) (vLastNat (J+1) (vFwdNat J jx)) (J+2) (by omega)]

/-! ### the spec halves of `gidneyAddMeasured` -/

theorem gidneyAddMeasured_binders : maGidneyAddMeasuredReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.mul (.lit 3) (.var "n"))))] := rfl

theorem gidneyAddMeasured_assumes : maGidneyAddMeasuredReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.mul (.lit 3) (.var "n")))) } := rfl

theorem gidneyAddMeasured_ensures : maGidneyAddMeasuredReq.ensures
    = some { ket := .w (.ketE
        (.app "vAll" [SExpr.sub (.var "n") (.lit 2), .var "x"])
        (.range .q (.lit 0) (SExpr.mul (.lit 3) (.var "n")))) } := rfl

set_option maxHeartbeats 2000000 in
theorem gidneyAddMeasured_correct (F : Nat) (c : Ctx) (dim J CB : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ))
    (hdim : 3*J+6 ≤ dim) (hcbn : 3*J+6 ≤ CB) (hcbd : CB + (J+2) ≤ dim) :
    specTriple maGidneyAddMeasuredReq maDefs (F + 2*J + 14) c dim
      (Com.useq (maFwdCom dim 0 J) (Com.useq (maCasCom dim 0 (J+2)) (maRevComAt dim 0 J CB))) := by
  refine specTriple_of_basis_mixture maGidneyAddMeasuredReq maDefs (F + 2*J + 14) c dim _ _ _
    gidneyAddMeasured_assumes gidneyAddMeasured_ensures rfl ?_
  rw [gidneyAddMeasured_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  have hln : cc.lookupVar "n" = ((J+2 : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvn : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "n") = ((J+2 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hln
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hW : ∀ f, SExpr.evalF maDefs f cc (SExpr.mul (.lit 3) (.var "n"))
      = ((3*(J+2) : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 3 (J+2) (valN_lit _ _ _ _) (hvn f)
  have hn2 : ∀ f, SExpr.evalF maDefs f cc (SExpr.sub (.var "n") (.lit 2))
      = ((J : Nat) : ℂ) := by
    intro f
    have h := valN_sub maDefs f cc _ _ (J+2) 2 (hvn f) (valN_lit _ _ _ _) (by omega)
    simpa using h
  have hvalue : SExpr.evalF maDefs (F + 2*J + 14) cc
      (SExpr.app "vAll" [SExpr.sub (.var "n") (.lit 2), .var "x"])
      = ((vAllNat J jx : Nat) : ℂ) :=
    ma_vAll_value F cc _ _ J jx (hn2 _) (hvx _)
  have hbasis : basisOf maDefs (F + 2*J + 14) cc
      (Writer.ketE (SExpr.var "x")
        (Band.range Space.q (SExpr.lit 0) (SExpr.mul (.lit 3) (.var "n"))))
      (fun _ => false) = writeBits (List.range (3*(J+2))) jx (fun _ => false) := by
    simp only [basisOf, wires_range_zero maDefs (F + 2*J + 14) cc _ (3*(J+2)) (hW _),
      valN_toN (hvx _)]
  -- the CHANNEL: the pure prefix, then the measured sweep
  have hchan : c_eval
      (Com.useq (maFwdCom dim 0 J) (Com.useq (maCasCom dim 0 (J+2)) (maRevComAt dim 0 J CB)))
      (pureOf dim (writeBits (List.range (3*(J+2))) jx (fun _ => false)))
      = bandMix dim CB (J+2) (writeBits (List.range (3*(J+2))) (vAllNat J jx) (fun _ => false)) := by
    rw [maCasCom_zero, maRevComAt_zero]
    show c_eval (maRevCom dim J CB)
      (c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J) (pureOf dim _))) = _
    rw [show c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J)
          (pureOf dim (writeBits (List.range (3*(J+2))) jx (fun _ => false))))
        = pureOf dim (writeBits (List.range (3*(J+2)))
            (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J jx))) (fun _ => false)) from
      maPrefix_chan dim J jx hdim]
    rw [MxLC_maRev dim J CB (by omega) (by omega) (by omega) _
      (fun i hi => by rw [writeBits_range, if_neg (by omega)]),
      vRev_band (3*(J+2)) J _ (by omega)]
    rfl
  refine ⟨bandMix dim CB (J+2) (writeBits (List.range (3*(J+2))) (vAllNat J jx) (fun _ => false)),
    bandMix_conjT dim CB (J+2) _, ?_, ?_⟩
  · refine bandMix_support dim CB _ (J+2) _ ?_
    intro h hh
    refine writer_proj_support maDefs (F + 2*J + 14) cc dim _ rfl h ?_
    intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F + 2*J + 14) cc _ _ (3*(J+2))
      (vAllNat J jx) (hW _) hvalue p hp
    refine ⟨by omega, ?_⟩
    rw [hh p.1 (by omega), writeBits_range, if_pos hlt]
    exact hval.symm
  · rw [hbasis]
    exact hchan

/-- ★★★★★★ **THE TWO HALVES MEET** — the circuit is the CORPUS's own lowering. -/
theorem gidneyAddMeasured_meets_its_spec (F : Nat) (c : Ctx) (dim J CB : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ))
    (hdim : 3*J+6 ≤ dim) (hcbn : 3*J+6 ≤ CB) (hcbd : CB + (J+2) ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 24 [("n", J+2), ("cb", CB)]
            (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
              [] dim [("n", J+2), ("cb", CB)] 0 = some C) :
    specTriple maGidneyAddMeasuredReq maDefs (F + 2*J + 14) c dim C := by
  rw [maAdd_lower] at hC
  cases hC
  exact gidneyAddMeasured_correct F c dim J CB hNc hdim hcbn hcbd

/-- ⚠⚠ **ANTI-VACUITY** at the smallest point the block's `requires` admits: `n = 2`, `cb = 6`,
    `dim = 8`, with the circuit SUPPLIED by the corpus's own lowering. -/
theorem gidneyAddMeasured_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt maGadgets [] 24 [("n", 0+2), ("cb", 6)]
          (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
            [] 8 [("n", 0+2), ("cb", 6)] 0 = some C
      ∧ specTriple maGidneyAddMeasuredReq maDefs (F + 2*0 + 14)
          { vars := [("n", ((2 : Nat) : ℂ))] } 8 C :=
  ⟨_, maAdd_lower 8 0 0 6,
    gidneyAddMeasured_meets_its_spec F { vars := [("n", ((2 : Nat) : ℂ))] } 8 0 6
      rfl (by omega) (by omega) (by omega) _ (maAdd_lower 8 0 0 6)⟩

theorem gidneyAddMeasured_requires_is_satisfiable (F : Nat) :
    maGidneyAddMeasuredReq.pre maDefs (F + 2*0 + 14)
      { vars := [("dim", ((8:Nat) : ℂ)), ("n", ((2:Nat) : ℂ)), ("cb", ((6:Nat) : ℂ))] } := by
  intro j _hj
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [SProp'.holds, CmpOp.rel, SExpr.evalF, Ctx.lookupVar, Ctx.withVar, toI] <;>
    norm_num

#print axioms gidneyAddMeasured_correct
#print axioms gidneyAddMeasured_meets_its_spec
#print axioms gidneyAddMeasured_row_is_satisfiable

end FormalRV.QParamSpec.CorpusMeasAdder

/-! ## P12 ROW (c) — `measAdder`, the PROGRAM block -/

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open FormalRV.BQAlgo
open Matrix

prog_def maProgC from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"

/-- ★★★ **THE PROGRAM'S RECORD BASE IS ALREADY PHYSICAL.**  The surface `gidneyAddMeasured(n, 0)`
    arrives here as `cb := 3*n` — `Circ.rebaseRecArgs` substituted the program's declared `q:`
    width for the surface `0`.  ⇒ the record band is `[3n, 4n)` and `requires 4*n ≤ dim` is exactly
    what contains it. -/
theorem maProgC_body : maProgC
    = Circ.call "gidneyAddMeasured"
        [GExpr.var "n", (GExpr.lit 3).mul (GExpr.var "n")] (MapExpr.gen (GExpr.var "#i")) := rfl

theorem maProg_lower (dim J : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 24 [("n", J+2)] maProgC).toBaseCom
        [] dim [("n", J+2)] 0
      = some (Com.useq (maFwdCom dim 0 J)
          (Com.useq (maCasCom dim 0 (J+2)) (maRevComAt dim 0 J (3*(J+2))))) := by
  show (match (FormalRV.QParam.elabAt maGadgets [] 22 [("n", J+2)]
                 (Circ.call "gidneyForward" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
                   [] dim [("n", J+2)] 0,
              (match (FormalRV.QParam.elabAt maGadgets [] 21 [("n", J+2)]
                       (Circ.call "finalCxCascade" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
                         [] dim [("n", J+2)] 0,
                     (FormalRV.QParam.elabAt maGadgets [] 21 [("n", J+2)]
                       (Circ.call "gidneyMeasReverse"
                         [GExpr.lit (J+2), GExpr.lit (3*(J+2))] MapExpr.idM)).toBaseCom
                         [] dim [("n", J+2)] 0 with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [maFwd_lower22 dim 0 J 0 [("n", J+2)], maCas_lower21 dim 0 J 0 [("n", J+2)],
    maRev_lower21 dim 0 J (3*(J+2)) [("n", J+2)]]

/-! ### the measurement-free prefix at an ARBITRARY basis state -/

theorem fpAct_fold : ∀ (m : Nat) (f : BasisFn),
    (List.range (m+1)).foldl (fun g k => fpAct k g) f = vFwd m f := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ M ih =>
      intro f
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih f]
      rfl

theorem cas_fold : ∀ (m : Nat) (f : BasisFn),
    (List.range m).foldl (fun g k => cxAct (3*k) (3*k+1) g) f = vCas m f := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ M ih =>
      intro f
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih f]
      rfl

theorem maPrefix_chan_gen (dim J : Nat) (hdim : 3*J+6 ≤ dim) (f : BasisFn) :
    c_eval (Com.useq (maFwdCom dim 0 J) (maCasCom0 dim (J+2))) (pureOf dim f)
      = pureOf dim (vCas (J+2) (vLast (J+1) (vFwd J f))) := by
  have hfwd : c_eval (maFwdCom dim 0 J) (pureOf dim f)
      = pureOf dim (vLast (J+1) (vFwd J f)) := by
    have hloop := c_eval_loop_basis (dim := dim) (fpCell dim 0) fpAct (List.range (J+1))
      (fun k hk g => by
        have hkM := List.mem_range.mp hk
        cases k with
        | zero => exact fpCell_zero_basis dim (by omega) g
        | succ K => exact fpCell_succ_basis dim K (by omega) g) f
    show c_eval (glCell dim 0 (J+1)) (c_eval _ (pureOf dim _)) = _
    rw [hloop, fpAct_fold J f, glCell_basis dim (J+1) (by omega) (by omega) _]
    rfl
  show c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J) (pureOf dim f)) = _
  rw [hfwd]
  have hloop2 := c_eval_loop_basis (dim := dim)
    (fun k => Com.embedU (BaseUCom.CNOT (3*k) (3*k+1)))
    (fun k g => cxAct (3*k) (3*k+1) g) (List.range (J+2))
    (fun k hk g => by
      have hkM := List.mem_range.mp hk
      exact ma_cx_chan dim (3*k) (3*k+1) (by omega) (by omega) (by omega) g)
    (vLast (J+1) (vFwd J f))
  simp only [maCasCom0]
  rw [hloop2, cas_fold (J+2) _]

theorem MxLC_maProg (dim J : Nat) (hdim : 4*(J+2) ≤ dim) :
    MxLC dim (3*(J+2)) (J+2)
      (Com.useq (maFwdCom dim 0 J)
        (Com.useq (maCasCom dim 0 (J+2)) (maRevComAt dim 0 J (3*(J+2)))))
      (vAll J) := by
  rw [maCasCom_zero, maRevComAt_zero]
  have hFr : Frames (3*(J+2)) (fun g => vCas (J+2) (vLast (J+1) (vFwd J g))) :=
    Frames_comp _ (fun g => vLast (J+1) (vFwd J g)) (vCas (J+2))
      (Frames_comp _ (vFwd J) (vLast (J+1))
        (Frames_vFwd _ J (by omega)) (Frames_vLast _ (J+1) (by omega)))
      (Frames_vCas _ (J+2) (by omega))
  intro f hf
  show c_eval (maRevCom dim J (3*(J+2)))
    (c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J) (pureOf dim f))) = _
  rw [show c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J) (pureOf dim f))
      = pureOf dim (vCas (J+2) (vLast (J+1) (vFwd J f))) from
    maPrefix_chan_gen dim J (by omega) f]
  rw [MxLC_maRev dim J (3*(J+2)) (by omega) (by omega) (by omega) _
    (fun i hi => by
      rw [Frames_fixes hFr f (3*(J+2)+i) (by omega)]
      exact hf i hi)]
  rfl

/-! ### the `ketConst` fold, and the basis the `assumes` writes -/

theorem foldl_setAt_not_mem (bit : Bool) : ∀ (L : List Nat) (h : BasisFn) (w : Nat), w ∉ L →
    L.foldl (fun g v => setAt g v bit) h w = h w := by
  intro L
  induction L with
  | nil => intro h w _; rfl
  | cons x xs ih =>
      intro h w hw
      have hne : w ≠ x := fun he => hw (List.mem_cons.mpr (Or.inl he))
      have hnm : w ∉ xs := fun hm => hw (List.mem_cons.mpr (Or.inr hm))
      rw [List.foldl_cons, ih (setAt h x bit) w hnm]
      show setAt h x bit w = h w
      rw [setAt_eq_update, update_neq _ _ _ _ hne]

theorem foldl_setAt_false : ∀ (L : List Nat) (h : BasisFn) (w : Nat), h w = false →
    L.foldl (fun g v => setAt g v false) h w = false := by
  intro L
  induction L with
  | nil => intro h w hh; exact hh
  | cons x xs ih =>
      intro h w hh
      rw [List.foldl_cons]
      refine ih (setAt h x false) w ?_
      show setAt h x false w = false
      rw [setAt_eq_update]
      by_cases he : w = x
      · rw [he, update_eq]
      · rw [update_neq _ _ _ _ he]; exact hh

theorem mem_strideWires (a st n w : Nat) : w ∈ strideWires a st n ↔ ∃ j, j < n ∧ w = a + st * j := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

end FormalRV.QParamSpec.CorpusMeasAdder

/-! ## P13 ROW (c) — the writer half, and the row -/

namespace FormalRV.QParamSpec.CorpusMeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.MeasAdder
open FormalRV.BQAlgo
open Matrix

abbrev maBand (o : Nat) : Band :=
  Band.strided Space.q (SExpr.lit o) (SExpr.mul (.lit 3) (.var "n")) (SExpr.lit 3)

theorem measAdder_binders : maMeasAdderReq.binders
    = [("a", some (SExpr.pow (.lit 2) (.var "n"))),
       ("b", some (SExpr.pow (.lit 2) (.var "n")))] := rfl

theorem measAdder_assumes : maMeasAdderReq.assumes
    = some { ket := .w (((Writer.ketE (.var "a") (maBand 0)).tensor
        (Writer.ketE (.var "b") (maBand 1))).tensor
        (Writer.ketConst false (maBand 2))) } := rfl

theorem measAdder_ensures : maMeasAdderReq.ensures
    = some { ket := .w (((Writer.ketE (.var "a") (maBand 0)).tensor
        (Writer.ketE (SExpr.mod (SExpr.add (.var "a") (.var "b"))
            (SExpr.pow (.lit 2) (.var "n"))) (maBand 1))).tensor
        (Writer.ketConst false (maBand 2))) } := rfl

theorem maBand_wires (F : Nat) (c : Ctx) (N o : Nat) (ho : o < 3) (hN : 1 ≤ N)
    (hW : SExpr.evalF maDefs F c (SExpr.mul (.lit 3) (.var "n")) = ((3*N : Nat) : ℂ)) :
    Band.wires maDefs F c (maBand o) = strideWires o 3 N := by
  rw [wires_strided_q maDefs F c _ _ _ o (3*N) 3
    (valN_lit _ _ _ _) hW (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

/-! ### the basis the `assumes` writes -/

noncomputable def maG0 (N av bv : Nat) : BasisFn :=
  (strideWires 2 3 N).foldl (fun g w => setAt g w false)
    (writeBits (strideWires 1 3 N) bv (writeBits (strideWires 0 3 N) av (fun _ => false)))

theorem maG0_read (N av bv i : Nat) (hi : i < N) : maG0 N av bv (3*i) = Nat.testBit av i := by
  rw [maG0, foldl_setAt_not_mem false _ _ (3*i) (by
      rw [mem_strideWires]; rintro ⟨j, _, hj⟩; omega),
    writeBits_stride_off 1 3 bv N _ (3*i) (fun j _ => by omega),
    show (3*i : Nat) = 0 + 3*i from by omega,
    writeBits_stride_at 0 3 av (by omega) N _ i hi]

theorem maG0_tgt (N av bv i : Nat) (hi : i < N) : maG0 N av bv (3*i+1) = Nat.testBit bv i := by
  rw [maG0, foldl_setAt_not_mem false _ _ (3*i+1) (by
      rw [mem_strideWires]; rintro ⟨j, _, hj⟩; omega),
    show (3*i+1 : Nat) = 1 + 3*i from by omega,
    writeBits_stride_at 1 3 bv (by omega) N _ i hi]

theorem maG0_carry (N av bv i : Nat) : maG0 N av bv (3*i+2) = false := by
  refine foldl_setAt_false _ _ (3*i+2) ?_
  rw [writeBits_stride_off 1 3 bv N _ (3*i+2) (fun j _ => by omega),
    writeBits_stride_off 0 3 av N _ (3*i+2) (fun j _ => by omega)]

theorem maG0_high (N av bv w : Nat) (hw : 3*N ≤ w) : maG0 N av bv w = false := by
  refine foldl_setAt_false _ _ w ?_
  rw [writeBits_stride_off 1 3 bv N _ w (fun j hj => by omega),
    writeBits_stride_off 0 3 av N _ w (fun j hj => by omega)]

/-! ### ★★★★★★ THE ROW -/

set_option maxHeartbeats 4000000 in
theorem measAdder_correct (F : Nat) (c : Ctx) (dim J : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ)) (hdim : 4*(J+2) ≤ dim) :
    specTriple maMeasAdderReq maDefs F c dim
      (Com.useq (maFwdCom dim 0 J)
        (Com.useq (maCasCom dim 0 (J+2)) (maRevComAt dim 0 J (3*(J+2))))) := by
  refine specTriple_of_basis_mixture maMeasAdderReq maDefs F c dim _ _ _
    measAdder_assumes measAdder_ensures rfl ?_
  rw [measAdder_binders]
  intro av hav bv hbv
  set cc := (c.withVar "a" ((av : Nat) : ℂ)).withVar "b" ((bv : Nat) : ℂ) with hcc
  have hln : cc.lookupVar "n" = ((J+2 : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hla : cc.lookupVar "a" = ((av : Nat) : ℂ) := by rw [hcc]; rfl
  have hlb : cc.lookupVar "b" = ((bv : Nat) : ℂ) := by rw [hcc]; rfl
  have hvn : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "n") = ((J+2 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hln
  have hva : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "a") = ((av : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hla
  have hvb : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "b") = ((bv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlb
  have hW : ∀ f, SExpr.evalF maDefs f cc (SExpr.mul (.lit 3) (.var "n"))
      = ((3*(J+2) : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 3 (J+2) (valN_lit _ _ _ _) (hvn f)
  have hpow : ∀ f, SExpr.evalF maDefs f cc (SExpr.pow (.lit 2) (.var "n"))
      = ((2^(J+2) : Nat) : ℂ) :=
    fun f => valN_pow _ _ _ _ _ 2 (J+2) (valN_lit _ _ _ _) (hvn f)
  have hsum : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.mod (SExpr.add (.var "a") (.var "b")) (SExpr.pow (.lit 2) (.var "n")))
      = (((av + bv) % 2^(J+2) : Nat) : ℂ) :=
    fun f => valN_mod _ _ _ _ _ (av+bv) (2^(J+2))
      (valN_add _ _ _ _ _ av bv (hva f) (hvb f)) (hpow f) (by positivity)
  -- the two binder bounds, read back as `Nat` inequalities
  have hav2 : av < 2^(J+2) := by
    have hp : SExpr.evalF maDefs F c (SExpr.pow (.lit 2) (.var "n")) = ((2^(J+2) : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 (J+2) (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hNc)
    rwa [valN_toN hp] at hav
  have hbv2 : bv < 2^(J+2) := by
    have hp : SExpr.evalF maDefs F (c.withVar "a" ((av : Nat) : ℂ))
        (SExpr.pow (.lit 2) (.var "n")) = ((2^(J+2) : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 (J+2) (valN_lit _ _ _ _)
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc))
    rwa [valN_toN hp] at hbv
  have hw0 := maBand_wires F cc (J+2) 0 (by omega) (by omega) (hW F)
  have hw1 := maBand_wires F cc (J+2) 1 (by omega) (by omega) (hW F)
  have hw2 := maBand_wires F cc (J+2) 2 (by omega) (by omega) (hW F)
  have hbasis : basisOf maDefs F cc
      (((Writer.ketE (.var "a") (maBand 0)).tensor
        (Writer.ketE (.var "b") (maBand 1))).tensor
        (Writer.ketConst false (maBand 2))) (fun _ => false)
      = maG0 (J+2) av bv := by
    simp only [basisOf, hw0, hw1, hw2, valN_toN (hva F), valN_toN (hvb F), maG0]
  -- the CLASSICAL content, from `MeasAdderClassical`
  obtain ⟨htgtv, hreadv, _⟩ :=
    measAdder_classical_S_holds J av bv (maG0 (J+2) av bv) hav2 hbv2
      (fun i hi => maG0_read (J+2) av bv i hi)
      (fun i hi => maG0_tgt (J+2) av bv i hi)
      (fun i _ => maG0_carry (J+2) av bv i)
  refine ⟨bandMix dim (3*(J+2)) (J+2) (vAll J (maG0 (J+2) av bv)),
    bandMix_conjT dim (3*(J+2)) (J+2) _, ?_, ?_⟩
  · refine bandMix_support dim (3*(J+2)) _ (J+2) _ ?_
    intro h hh
    refine writer_proj_support maDefs F cc dim _ rfl h ?_
    intro p hp
    simp only [writerCells, hw0, hw1, hw2, valN_toN (hva F), valN_toN (hsum F),
      List.mem_append, List.mem_map] at hp
    rcases hp with ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · obtain ⟨hq2, hq1⟩ := stride_zipIdx_mem 0 3 (J+2) q hq
      refine ⟨by omega, ?_⟩
      rw [hh q.1 (by omega), hq1]
      show vAll J (maG0 (J+2) av bv) (0 + 3*q.2) = Nat.testBit av q.2
      rw [show (0 + 3*q.2 : Nat) = read_idx q.2 from by
            show (0 + 3*q.2 : Nat) = 3 * q.2; omega,
        ← gidney_read_val_testBit (J+2) (vAll J (maG0 (J+2) av bv)) q.2 hq2, hreadv]
    · obtain ⟨hq2, hq1⟩ := stride_zipIdx_mem 1 3 (J+2) q hq
      refine ⟨by omega, ?_⟩
      rw [hh q.1 (by omega), hq1]
      show vAll J (maG0 (J+2) av bv) (1 + 3*q.2) = Nat.testBit ((av+bv) % 2^(J+2)) q.2
      rw [show (1 + 3*q.2 : Nat) = target_idx q.2 from by
            show (1 + 3*q.2 : Nat) = 3 * q.2 + 1; omega,
        ← gidney_target_val_testBit (J+2) (vAll J (maG0 (J+2) av bv)) q.2 hq2, htgtv]
    · obtain ⟨hq2, hq1⟩ := stride_zipIdx_mem 2 3 (J+2) q hq
      refine ⟨by omega, ?_⟩
      rw [hh q.1 (by omega), hq1]
      show vAll J (maG0 (J+2) av bv) (2 + 3*q.2) = false
      rw [show (2 + 3*q.2 : Nat) = carry_idx q.2 from by
            show (2 + 3*q.2 : Nat) = 3 * q.2 + 2; omega]
      exact vAll_clears_carries J _ q.2 hq2
  · rw [hbasis]
    exact MxLC_maProg dim J hdim _
      (fun i _ => maG0_high (J+2) av bv (3*(J+2)+i) (by omega))

theorem measAdder_meets_its_spec (F : Nat) (c : Ctx) (dim J : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ)) (hdim : 4*(J+2) ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 24 [("n", J+2)] maProgC).toBaseCom
              [] dim [("n", J+2)] 0 = some C) :
    specTriple maMeasAdderReq maDefs F c dim C := by
  rw [maProg_lower] at hC
  cases hC
  exact measAdder_correct F c dim J hNc hdim

/-- ⚠⚠ **ANTI-VACUITY**: `2 ≤ n`, `3*n ≤ dim`, `4*n ≤ dim` and `hC` discharged together at the
    smallest admitted point `n = 2`, `dim = 8`, with the circuit SUPPLIED by the corpus's own
    `prog_def` lowering. -/
theorem measAdder_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt maGadgets [] 24 [("n", 0+2)] maProgC).toBaseCom
          [] 8 [("n", 0+2)] 0 = some C
      ∧ specTriple maMeasAdderReq maDefs F { vars := [("n", ((2 : Nat) : ℂ))] } 8 C :=
  ⟨_, maProg_lower 8 0,
    measAdder_meets_its_spec F { vars := [("n", ((2 : Nat) : ℂ))] } 8 0
      rfl (by omega) _ (maProg_lower 8 0)⟩

theorem measAdder_requires_is_satisfiable (F : Nat) :
    maMeasAdderReq.pre maDefs F
      { vars := [("dim", ((8:Nat) : ℂ)), ("n", ((2:Nat) : ℂ))] } := by
  intro j _hj k _hk
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [SProp'.holds, CmpOp.rel, SExpr.evalF, Ctx.lookupVar, Ctx.withVar, toI] <;>
    norm_num

#print axioms measAdder_correct
#print axioms measAdder_meets_its_spec
#print axioms measAdder_row_is_satisfiable

end FormalRV.QParamSpec.CorpusMeasAdder

