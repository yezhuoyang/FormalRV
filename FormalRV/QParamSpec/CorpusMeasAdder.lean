/-

  FormalRV.QParamSpec.CorpusMeasAdder — ★★★★ **`30_MeasAdder.prog`, BOUND TO LEAN.**



  ★ The corpus's largest uniform block: 12 gadgets, 13 spec blocks, and — measured by the corpus

  survey on 2026-08-22 — **13 of 13 are `basis → basis`**, i.e. every one of them is in scope for

  `CorpusRail.specTriple_of_basis_relabel`.  No phase, no Σ, no `|±⟩`.



  ⚠ This file is BINDINGS ONLY until a row is discharged below.  A corpus of `qparmspec_def`s with

  no theorem about them is `a-green-module-can-be-dead-only-a-consumer-reveals-it` — the parse is

  not the proof.  The pins are `rfl`, so they at least fail loudly if the `.prog` drifts.



  ⚠⚠ The `define` table here is DEEP — `flip`/`xorInto`/`cxV` call each other, and `.app` is the

  only fuel-consuming arm, so any row mentioning them must carry `fuel + k` for `k` at least the

  call depth (`recursive-defines-are-fuel-bounded`).  Read them through `CorpusRail` §3.



  No `sorry`, no `axiom`, no `native_decide`.

-/

import FormalRV.QParamSpec.CorpusRail

import FormalRV.QParamSpec.QParamFromProg

import FormalRV.QParamSpec.FromProg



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
prog_env maGadgets from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog"
qparmspec_defs maDefs from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog"



/-! ## §2 THE THIRTEEN BLOCKS -/



qparmspec_def maMeasAdderReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "measAdder"

qparmspec_def maGidneyAddMeasuredReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyAddMeasured"

qparmspec_def maGidneyForwardReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyForward"

qparmspec_def maGidneyForwardPropReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyForwardProp"

qparmspec_def maGidneyInteriorReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyInterior"

qparmspec_def maGidneyFirstReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyFirst"

qparmspec_def maGidneyLastReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyLast"

qparmspec_def maFinalCxCascadeReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "finalCxCascade"

qparmspec_def maGidneyMeasReverseReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyMeasReverse"

qparmspec_def maGidneyMeasLastRevReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyMeasLastRev"

qparmspec_def maGidneyMeasInteriorRevReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyMeasInteriorRev"

qparmspec_def maGidneyMeasFirstRevReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "gidneyMeasFirstRev"

qparmspec_def maMeasANDNReleaseReq from "FormalRV/QParamSpec/QParam/30_MeasAdder.prog" for "measANDNRelease"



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

set_option maxHeartbeats 4000000 in
theorem finalCxCascade_correct (F : Nat) (c : Ctx) (dim N : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hN1 : 1 ≤ N) (hdim : 3*N-1 ≤ dim) :
    specTriple maFinalCxCascadeReq maDefs (F + (2*N+5)) c dim
      ((List.range N).foldl
        (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (3*k) (3*k+1)))) Com.cskip) := by
  refine specTriple_of_basis_relabel maFinalCxCascadeReq maDefs (F + (2*N+5)) c dim _ _ _
    (fun c' => writeBits (List.range (3*N-1))
        (toN (SExpr.evalF maDefs (F + (2*N+5)) c'
                (SExpr.app "vCas" [SExpr.var "n", SExpr.var "x"])))
        (fun _ => false))
    finalCxCascade_assumes finalCxCascade_ensures rfl rfl ?_
  rw [finalCxCascade_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  -- `n` is a GADGET PARAMETER, not a spec binder: it survives the `withVar "x"` untouched.
  have hln : cc.lookupVar "n" = (N : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvn : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "n") = ((N : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hln
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  -- ⚠ the band width is MONUS; this is where `requires 1 ≤ n` is spent.
  have hWd : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.sub (SExpr.mul (.lit 3) (.var "n")) (.lit 1)) = ((3*N-1 : Nat) : ℂ) :=
    fun f => valN_sub _ _ _ _ _ (3*N) 1
      (valN_mul _ _ _ _ _ 3 N (valN_lit _ _ _ _) (hvn f)) (valN_lit _ _ _ _) (by omega)
  have hvalue := ma_vCas_value jx N F cc (SExpr.var "n") (SExpr.var "x") hvn hvx
  have hV : toN (SExpr.evalF maDefs (F + (2*N+5)) cc
      (SExpr.app "vCas" [SExpr.var "n", SExpr.var "x"])) = vCasNat N jx := valN_toN hvalue
  refine ⟨?_, ?_⟩
  · -- the ensures CELLS agree with `act` — by MEMBERSHIP, the band has no finite case list
    intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F + (2*N+5)) cc _ _ (3*N-1)
      (vCasNat N jx) (hWd _) hvalue p hp
    refine ⟨by omega, ?_⟩
    simp only [hV, writeBits_range, if_pos hlt]
    exact hval.symm
  · -- the CHANNEL relabels — one lowering fact and one CELL action, trip count symbolic
    have hin : basisOf maDefs (F + (2*N+5)) cc
        (Writer.ketE (SExpr.var "x")
          (Band.range Space.q (SExpr.lit 0) (SExpr.sub (SExpr.mul (.lit 3) (.var "n")) (.lit 1))))
        (fun _ => false) = writeBits (List.range (3*N-1)) jx (fun _ => false) := by
      simp only [basisOf, wires_range_zero maDefs (F + (2*N+5)) cc _ (3*N-1) (hWd _),
                 valN_toN (hvx _)]
    rw [hin]
    simp only [hV]
    -- ⚠ the cell's wires GROW with `k`, so `c_eval_cx_basis`'s `< dim` is available only under
    --   `k ∈ List.range N` — which is exactly why §5's hypothesis is bounded.
    have hloop := c_eval_loop_basis (dim := dim)
      (fun k => Com.embedU (BaseUCom.CNOT (3*k) (3*k+1)))
      (fun k g => update g (3*k+1) (xor (g (3*k+1)) (g (3*k))))
      (List.range N)
      (fun k hk g => c_eval_cx_basis dim (3*k) (3*k+1)
        (by have := List.mem_range.mp hk; omega)
        (by have := List.mem_range.mp hk; omega) (by omega) g)
      (writeBits (List.range (3*N-1)) jx (fun _ => false))
    exact hloop.trans (congrArg (pureOf dim) (vCas_fold_eq N jx N (le_refl N)))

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

end FormalRV.QParamSpec.CorpusMeasAdder

