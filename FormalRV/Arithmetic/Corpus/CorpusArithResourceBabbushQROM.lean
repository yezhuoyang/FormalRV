/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceBabbushQROM — ★★★★★
  **`FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog`, BOUND TO LEAN AND PRICED FOR THE FIRST
  TIME.**

  ⚠⚠ **NOTHING HAD EVER PRICED A ROW OF THIS FILE.**  An earlier handoff recorded it as *"NO FILE
  EXISTS"*; the next said *"every row surveyed AGREES with its declared block"*.  Both were wrong
  in different directions — the file has 30 gadgets and parses, but it had no `prog_env` anywhere
  in the tree, so **a survey was all anyone had ever done and a survey is not a pricing.**  §1
  binds it; §3/§4 are the first two rows to go through `Circ.cost?`.

  ★ WHAT IS CLOSED HERE: `bqLeafCopy` and `bqLeafCopyRev`, the two LEAF rows.  Measured first, at
  two table entries with different popcounts (`T[0] = 5 → 2`, `T[3] = 14 → 3`), on BOTH gadgets —
  four points, all agreeing with `babbushqrom.prog`.  No `.prog` line was touched.

  ★ THE OTHER FIVE ROWS ARE BLOCKED AND IT IS THE CAMPAIGN'S ONE REMAINING STRUCTURAL HOLE.
  `bqTree`/`bqTreeRev` CALL THEMSELVES, and `bqRead`/`bqReadRev`/`bqLookupAdd` wrap them.
  `QParamSpec/CostSelfRec.lean` proves the recurrence `T d = (2^d − 1)·p + 2^d·l` but is not yet
  instantiable — see §5.

  ## ⚠ THE TWO GADGETS ARE THE SAME ACTION AND MUST STILL BE PRICED TWICE

  `bqLeafCopyRev` emits the same CXs in the opposite order.  They share one control and hit
  DISJOINT targets, so they commute and the basis action is identical — but `Circ.cost?` walks a
  TERM, and the two terms differ, so one row does not license the other.  ★ What the two proofs
  share is the RAIL, not the theorem: the forward one is `Grover.sum_bitmask` directly, the
  reversed one is `Finset.sum_range_reflect` and then the same `sum_bitmask`.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas.  `ops` dispatches to
  `True`; the `trivial` is on its own line so that stays visible.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  After editing
  `babbushqrom.prog`, change THIS file or the `rfl`-pinned parses below keep the OLD text.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall
import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookupIter
import FormalRV.QParamSpec.Cost.CostSelfRec
open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceBabbushQROM

open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popcBody popc_value_gen)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN sum_bitmask cost_unrollAsc_sum)

/-! ## §1 ★★★★★★ THE FILE, AS A PARSE — the FIRST binding of `babbushqrom.prog` in Lean -/

prog_env bqG from "FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog"
qparmspec_defs bqD from "FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog"

/-- ⚠ ANTI-DRIFT: the file's gadget count, pinned.  A gadget added or removed breaks the build
    here rather than silently changing what the rows below are about. -/
theorem bqG_is_the_file : bqG.length = 30 := rfl

/-- ★ `popc` and `bit` reach this file through `babbushqrom.prog`'s `use ../Cuccaro/cuccaro.prog`.
    ⚠ That these lookups succeed AT ALL is the check that the `use` really spliced the defines. -/
theorem bq_popc_lookup : bqD.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"], body := popcBody }) := rfl

theorem bq_bit_lookup : bqD.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl


/-! ## §2 THE TWO CELLS — a `CX` gated on a bit of an ARRAY entry

⚠ THE MASK IS AN ARRAY READ (`T[tOff + v]`), so it stays a `GExpr`: `GExpr.idx` and `GExpr.lit`
are different constructors and only their VALUES agree.  The value arrives as a hypothesis, and
that hypothesis is quantified over the `VarEnv` because the loop binder extends it every trip.
(Free in practice — the mask's indices are literalised, so its value never reads a `VarEnv`.) -/

/-- the FORWARD cell — bit `j`, target `wordBase + wordStride * j`. -/
abbrev leafCell (SEL WB WS : Nat) (mask : GExpr) : Circ :=
  Circ.ite (GPred.testBit mask (GExpr.var "j"))
    (Circ.CX (GExpr.lit SEL)
      (GExpr.add (GExpr.lit WB) (GExpr.mul (GExpr.lit WS) (GExpr.var "j"))))
    Circ.skip

/-- the REVERSED cell — bit `(nWord−1)−j`, target likewise. -/
abbrev leafCellRev (SEL WB WS NW : Nat) (mask : GExpr) : Circ :=
  Circ.ite (GPred.testBit mask
      (GExpr.sub (GExpr.sub (GExpr.lit NW) (GExpr.lit 1)) (GExpr.var "j")))
    (Circ.CX (GExpr.lit SEL)
      (GExpr.add (GExpr.lit WB)
        (GExpr.mul (GExpr.lit WS)
          (GExpr.sub (GExpr.sub (GExpr.lit NW) (GExpr.lit 1)) (GExpr.var "j")))))
    Circ.skip

theorem leafCell_cost (F SEL WB WS TV : Nat) (env : VarEnv) (aenv : ArrEnv) (mask : GExpr)
    (hm : ∀ e : VarEnv, GExpr.eval e aenv mask = TV) : ∀ k,
    Circ.cost? env aenv (elabAt bqG aenv (F+2) (("j", 0+k) :: env) (leafCell SEL WB WS mask))
      = some ({ cliff := if Nat.testBit TV k then 1 else 0 } : Cost) := by
  intro k
  rw [Nat.zero_add]
  by_cases h : Nat.testBit TV k
  · rw [if_pos h,
      FormalRV.QParam.elab_ite_true bqG aenv (F+1) (("j", k) :: env)
        (show (GPred.testBit mask (GExpr.var "j")).eval (("j", k) :: env) aenv = true from by
          show Nat.testBit (FormalRV.Symbolic.NExpr.eval (("j", k) :: env) aenv mask) _ = true
          rw [hm]; exact h) _ _]
    rfl
  · rw [if_neg h,
      FormalRV.QParam.elab_ite_false bqG aenv (F+1) (("j", k) :: env)
        (show (GPred.testBit mask (GExpr.var "j")).eval (("j", k) :: env) aenv = false from by
          show Nat.testBit (FormalRV.Symbolic.NExpr.eval (("j", k) :: env) aenv mask) _ = false
          rw [hm]; simpa using h) _ _]
    rfl

theorem leafCellRev_cost (F SEL WB WS NW TV : Nat) (env : VarEnv) (aenv : ArrEnv) (mask : GExpr)
    (hm : ∀ e : VarEnv, GExpr.eval e aenv mask = TV) : ∀ k,
    Circ.cost? env aenv (elabAt bqG aenv (F+2) (("j", 0+k) :: env)
        (leafCellRev SEL WB WS NW mask))
      = some ({ cliff := if Nat.testBit TV (NW - 1 - k) then 1 else 0 } : Cost) := by
  intro k
  rw [Nat.zero_add]
  by_cases h : Nat.testBit TV (NW - 1 - k)
  · rw [if_pos h,
      FormalRV.QParam.elab_ite_true bqG aenv (F+1) (("j", k) :: env)
        (show (GPred.testBit mask
            (GExpr.sub (GExpr.sub (GExpr.lit NW) (GExpr.lit 1)) (GExpr.var "j"))).eval
              (("j", k) :: env) aenv = true from by
          show Nat.testBit (FormalRV.Symbolic.NExpr.eval (("j", k) :: env) aenv mask) _ = true
          rw [hm]; exact h) _ _]
    rfl
  · rw [if_neg h,
      FormalRV.QParam.elab_ite_false bqG aenv (F+1) (("j", k) :: env)
        (show (GPred.testBit mask
            (GExpr.sub (GExpr.sub (GExpr.lit NW) (GExpr.lit 1)) (GExpr.var "j"))).eval
              (("j", k) :: env) aenv = false from by
          show Nat.testBit (FormalRV.Symbolic.NExpr.eval (("j", k) :: env) aenv mask) _ = false
          rw [hm]; simpa using h) _ _]
    rfl

/-- ★ the `clifford` line as a VALUE — `popc(nWord, T[tOff+v])`.  ⚠ `hTc` is the SPEC-side table
    read and it is a SEPARATE hypothesis from the circuit side's: one is `ArrEnv`, the other is
    `Ctx.lookupArr`.  A row that assumed they agreed would be assuming the obligation. -/
theorem v_leaf (F : Nat) (c : Ctx) (NW TO V TV : Nat)
    (hnw : c.lookupVar "nWord" = ((NW : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ)) :
    SExpr.evalF bqD (F+2) c
        (SExpr.app "popc" [SExpr.var "nWord",
          SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])
      = ((popcN TV NW : Nat) : ℂ) := by
  refine popc_value_gen bqD bq_popc_lookup bq_bit_lookup F c _ _ NW TV
    (valN_var _ _ _ _ _ hnw) ?_
  rw [evalF_idx_any,
    valN_toN (valN_add bqD (F+1) c _ _ TO V (valN_var _ _ _ _ _ hto) (valN_var _ _ _ _ _ hv))]
  exact hTc


/-! ## §3 ★★★★★★ `bqLeafCopy` — the FORWARD leaf, priced by `sum_bitmask` directly -/

qparmspec_def rLC from "FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog" for "bqLeafCopy"

theorem bqLeafCopy_resource_is_the_parse :
    rLC.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford,
           SExpr.app "popc" [SExpr.var "nWord",
             SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.app "popc" [SExpr.var "nWord",
             SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])] := rfl

theorem bqLeafCopy_resource_is_not_empty : rLC.resource ≠ [] := by
  rw [bqLeafCopy_resource_is_the_parse]; simp

theorem bqLeafCopy_cost_G (F : Nat) (env : VarEnv) (aenv : ArrEnv)
    (selE wbE wsE nwE vE toE : GExpr) (TV : Nat)
    (hTa : ∀ e : VarEnv, GExpr.eval e aenv
      (GExpr.idx "T" (GExpr.add (GExpr.lit (toE.eval env aenv))
        (GExpr.lit (vE.eval env aenv)))) = TV) :
    Circ.cost? env aenv (elabAt bqG aenv (F+4) env
        (Circ.call "bqLeafCopy" [selE, wbE, wsE, nwE, vE, toE] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN TV (nwE.eval env aenv),
               rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt bqG aenv (F+2) (("j", 0+k) :: env)
        (leafCell (selE.eval env aenv) (wbE.eval env aenv) (wsE.eval env aenv)
          (GExpr.idx "T" (GExpr.add (GExpr.lit (toE.eval env aenv))
            (GExpr.lit (vE.eval env aenv))))))
      (nwE.eval env aenv)).costN? 0 env aenv = _
  rw [cost_unrollAsc_sum env aenv 0
        (fun k => ({ cliff := if Nat.testBit TV k then 1 else 0 } : Cost))
        (leafCell_cost F (selE.eval env aenv) (wbE.eval env aenv) (wsE.eval env aenv) TV
          env aenv _ hTa) (nwE.eval env aenv)]
  simp only [Option.some.injEq, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  rfl

theorem bqLeafCopy_specCostOK (F : Nat) (c : Ctx) (NW TO V TV : Nat)
    (hnw : c.lookupVar "nWord" = ((NW : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ)) :
    specCostOK rLC bqD (F+2) c
      { t := 0, toff := 0, cliff := popcN TV NW, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [bqLeafCopy_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN TV NW) (v_leaf F c NW TO V TV hnw hto hv hTc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

/-- ⚠⚠ THE NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem bqLeafCopy_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (NW TO V TV : Nat)
    (hnw : c.lookupVar "nWord" = ((NW : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN TV NW) :
    ¬ specCostOK rLC bqD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.app "popc" [SExpr.var "nWord",
        SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]) ∈ rLC.resource := by
    rw [bqLeafCopy_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF bqD (F+2) c
      (SExpr.app "popc" [SExpr.var "nWord",
        SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := popcN TV NW) (v_leaf F c NW TO V TV hnw hto hv hTc)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at `nWord = 4`, `T[tOff+v] = 5`: the true `clifford` is `popc(4,5) = 2`. -/
theorem bqLeafCopy_refutes_five_at_four_five (F : Nat) (c : Ctx) (TO V : Nat)
    (hnw : c.lookupVar "nWord" = ((4 : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rLC bqD (F+2) c { cliff := 5 } :=
  bqLeafCopy_refutes_a_wrong_clifford F c 4 TO V 5 hnw hto hv hTc { cliff := 5 } (by decide)

#print axioms bqLeafCopy_cost_G
#print axioms bqLeafCopy_specCostOK
#print axioms bqLeafCopy_refutes_a_wrong_clifford


/-! ## §4 `bqLeafCopyRev` — THE SAME ACTION, A DIFFERENT TERM, AND IT MUST BE PRICED SEPARATELY

★ The CXs share one control and hit disjoint targets, so reversing the emission order cannot
change the basis ACTION — the `.prog` margin proves that.  But `Circ.cost?` walks a TERM, and the
two terms are not equal, so §3 licenses nothing here.  What transfers is the RAIL:
`Finset.sum_range_reflect` turns the reversed componentwise sum into the forward one and then it is
`sum_bitmask` again, exactly as in `CorpusArithResourceUnaryLookupIter` §3/§4. -/

qparmspec_def rLCR from "FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog" for "bqLeafCopyRev"

theorem bqLeafCopyRev_resource_is_the_parse :
    rLCR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford,
           SExpr.app "popc" [SExpr.var "nWord",
             SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.app "popc" [SExpr.var "nWord",
             SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])] := rfl

theorem bqLeafCopyRev_resource_is_not_empty : rLCR.resource ≠ [] := by
  rw [bqLeafCopyRev_resource_is_the_parse]; simp

theorem bqLeafCopyRev_cost_G (F : Nat) (env : VarEnv) (aenv : ArrEnv)
    (selE wbE wsE nwE vE toE : GExpr) (TV : Nat)
    (hTa : ∀ e : VarEnv, GExpr.eval e aenv
      (GExpr.idx "T" (GExpr.add (GExpr.lit (toE.eval env aenv))
        (GExpr.lit (vE.eval env aenv)))) = TV) :
    Circ.cost? env aenv (elabAt bqG aenv (F+4) env
        (Circ.call "bqLeafCopyRev" [selE, wbE, wsE, nwE, vE, toE] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN TV (nwE.eval env aenv),
               rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt bqG aenv (F+2) (("j", 0+k) :: env)
        (leafCellRev (selE.eval env aenv) (wbE.eval env aenv) (wsE.eval env aenv)
          (nwE.eval env aenv)
          (GExpr.idx "T" (GExpr.add (GExpr.lit (toE.eval env aenv))
            (GExpr.lit (vE.eval env aenv))))))
      (nwE.eval env aenv)).costN? 0 env aenv = _
  rw [cost_unrollAsc_sum env aenv 0
        (fun k => ({ cliff := if Nat.testBit TV ((nwE.eval env aenv) - 1 - k)
                      then 1 else 0 } : Cost))
        (leafCellRev_cost F (selE.eval env aenv) (wbE.eval env aenv) (wsE.eval env aenv)
          (nwE.eval env aenv) TV env aenv _ hTa) (nwE.eval env aenv)]
  simp only [Option.some.injEq, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  rw [Finset.sum_range_reflect
    (fun j => if Nat.testBit TV j then 1 else 0) (nwE.eval env aenv)]
  rfl

theorem bqLeafCopyRev_specCostOK (F : Nat) (c : Ctx) (NW TO V TV : Nat)
    (hnw : c.lookupVar "nWord" = ((NW : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ)) :
    specCostOK rLCR bqD (F+2) c
      { t := 0, toff := 0, cliff := popcN TV NW, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [bqLeafCopyRev_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN TV NW) (v_leaf F c NW TO V TV hnw hto hv hTc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

theorem bqLeafCopyRev_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (NW TO V TV : Nat)
    (hnw : c.lookupVar "nWord" = ((NW : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN TV NW) :
    ¬ specCostOK rLCR bqD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.app "popc" [SExpr.var "nWord",
        SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]) ∈ rLCR.resource := by
    rw [bqLeafCopyRev_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF bqD (F+2) c
      (SExpr.app "popc" [SExpr.var "nWord",
        SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := popcN TV NW) (v_leaf F c NW TO V TV hnw hto hv hTc)] at h2
  exact hk (by exact_mod_cast h2)

theorem bqLeafCopyRev_refutes_five_at_four_five (F : Nat) (c : Ctx) (TO V : Nat)
    (hnw : c.lookupVar "nWord" = ((4 : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rLCR bqD (F+2) c { cliff := 5 } :=
  bqLeafCopyRev_refutes_a_wrong_clifford F c 4 TO V 5 hnw hto hv hTc { cliff := 5 } (by decide)

#print axioms bqLeafCopyRev_cost_G
#print axioms bqLeafCopyRev_specCostOK
#print axioms bqLeafCopyRev_refutes_a_wrong_clifford


/-! ## §5 ⚠⚠⚠ THE OTHER FIVE ROWS — BLOCKED, AND THE OBSTRUCTION IS MEASURED

`bqTree`, `bqTreeRev`, `bqRead`, `bqReadRev`, `bqLookupAdd`.

★ `bqTree` CALLS ITSELF (`babbushqrom.prog`, the `if d != 0` arm), and `bqRead`/`bqReadRev`/
`bqLookupAdd` wrap it.  No rule on the `unrollAsc`/`unrollDown`/`unrollHead` rail applies, because
there is no loop constructor in the body at all.

✅ `QParamSpec/CostSelfRec.lean` PROVES THE RECURRENCE — `T 0 = l`, `T (d+1) = p + (T d + T d)` ⟹
`T d = (2^d − 1)·p + 2^d·l`, one induction, axiom-clean, with a satisfiability witness.
⚠ **IT IS NOT YET INSTANTIABLE AND THE OBSTRUCTION IS MEASURED, NOT GUESSED.** Unfolding a
self-recursive skeleton one level gives a RIGHT-NESTED chain, and `elab_seq` spends one fuel per
nesting level, so the two recursive children land at DIFFERENT fuels (`f − 6` and `f − 8` for
`phPhaseWalkSkeleton`) while the rule wants both at one depth index.  The next step is a
fuel-indexed statement (`∀ f, 6·d + 2 ≤ f → …`, induct) or a joint groundness+cost induction.

⚠ `groundAfter` CANNOT HELP HERE, and it is worth knowing why: it is substitution-blind, so it
cannot see `d` decrease, and it returns `false` for a self-recursive gadget at every numeral fuel.
That is the exact opposite of its role in `CostCallLoop`, where it made the transport free.

★ CONCRETE-DEPTH INSTANCES PRICE FINE TODAY — `bqTree`'s declared `toffoli: 2^d − 1` is exactly the
closed form — so the gap is precisely the parametric step.  **SEVENTEEN rows tree-wide sit behind
this one rule**, which makes it the highest-leverage item left on the campaign, ahead of breadth.
⚠ DO NOT RE-SURVEY THESE FIVE. -/


/-! ## §5 ★★★★★★ `bqTree` — THE SECOND Σ-LEAF SELF-RECURSION, AND `i` IS NOT A FREE INDEX

★ `bqTree` is the same SHAPE as `ulGrayWalk`: a binary self-recursion whose leaves are table reads,
so `cost_selfrec_binary_leafsum_fueled` prices it and the lane owes exactly one `Finset` fact.

⚠⚠⚠ **`i` IS DETERMINED BY `d`, AND THE `resource` LINE IS ONLY TRUE BECAUSE IT IS.**  The declared
`Σ k < 2^d . popc(nWord, T[tOff + v + k])` says the leaves under a node are the CONTIGUOUS block
`{v … v + 2^d − 1}`.  The body's left child shifts the prefix by `2^i`, so that block is contiguous
only when `2^i = 2^(d−1)`.  `bqTree`'s own `requires` says `d = i + 1`, so this is the row's stated
precondition and not a gap — but a family indexed by `d` AND `i` independently would have an
`hS` that is FALSE, and the failure would look like a wrong Σ rather than a missing hypothesis.
The family below therefore carries `i = d − 1` in its ARGUMENTS: there is no `i` to get wrong.

⚠ The two children land at the SAME fuel (`f − 6` both) because the node is FIVE statements, not
seven: `seq s1 (seq s2 (seq s3 (seq s4 s5)))` gives `s4` and `s5` the same fuel.  `bqTreeRev`
reverses the order and its children land at `f − 3` and `f − 4` — different offsets for the same
recursion, which is why the rule takes two. -/

open FormalRV.QParamSpec.CostSelfRec (scale cost_selfrec_binary_leafsum_fueled)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter (list_range_map_sum)

/-- ★ `ccAdder` over `babbushqrom.prog`'s own env — cited through the `use` chain. -/
theorem ccAdder_cost (N B F : Nat) (eenv lenv : VarEnv) (aenv : ArrEnv) :
    Circ.cost? lenv aenv (elabAt bqG aenv (F+9) eenv
        (Circ.call "ccAdder" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 14*N, toff := 2*N, cliff := 4*N, rot := 0, meas := 0 } :=
  FormalRV.QParamSpec.CorpusArithResourceSmall.ccAdder_cost N B F eenv lenv aenv

/-- ★ the only `Finset` fact this lane owes: a range splits at any point. -/
theorem sum_range_split (m n : Nat) (f : Nat → Nat) :
    ∑ k ∈ Finset.range (m+n), f k
      = (∑ k ∈ Finset.range m, f k) + ∑ k ∈ Finset.range n, f (m+k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      omega

variable (AB AS WB WS NB NS NW TO : Nat) (TVa : Nat → Nat) (aenv : ArrEnv) (env : VarEnv)

/-- the thirteen arguments at a site.  ⚠ `i` is `d − 1` BY CONSTRUCTION — see the header. -/
abbrev btArgs (d : Nat) (x : Nat × Nat × Nat) : List GExpr :=
  [GExpr.lit d, GExpr.lit (d - 1), GExpr.lit x.1, GExpr.lit x.2.1, GExpr.lit x.2.2,
   GExpr.lit AB, GExpr.lit AS, GExpr.lit WB, GExpr.lit WS, GExpr.lit NB, GExpr.lit NS,
   GExpr.lit NW, GExpr.lit TO]

abbrev btC (d f : Nat) (x : Nat × Nat × Nat) : Circ :=
  elabAt bqG aenv f env
    (Circ.call "bqTree" (btArgs AB AS WB WS NB NS NW TO d x) MapExpr.idM)

abbrev btCR (d f : Nat) (x : Nat × Nat × Nat) : Circ :=
  elabAt bqG aenv f env
    (Circ.call "bqTreeRev" (btArgs AB AS WB WS NB NS NW TO d x) MapExpr.idM)

/-- the site is `(base, sel, v)`.  ⚠ THE LEFT CHILD TAKES THE UPPER HALF OF THE TABLE BLOCK
    (`v + 2^d`) and the SECOND ancilla pair; the right child keeps `v`. -/
abbrev btKidL (d : Nat) (x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (x.1 + 2, NB + NS * x.1, x.2.2 + 2^d)

abbrev btKidR (d : Nat) (x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (x.1 + 2^(d+1), NB + NS * (x.1 + 1), x.2.2)

/-- the per-node price: one `CCX` and two `CX`. -/
abbrev btP : Cost := { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 }

/-- the LEAF TOTAL under a site — the `.prog`'s own `Σ k < 2^d . popc(nWord, T[tOff + v + k])`. -/
abbrev btS (d : Nat) (x : Nat × Nat × Nat) : Cost :=
  { t := 0, toff := 0,
    cliff := ∑ k ∈ Finset.range (2^d), popcN (TVa (TO + x.2.2 + k)) NW,
    rot := 0, meas := 0 }

abbrev btThr (d : Nat) : Nat := 6*d + 6

abbrev btThrR (d : Nat) : Nat := 4*d + 6

/-- §5.1 ★★★★★ THE INDEX SPLIT — the whole `Finset` content of both trees. -/
theorem bt_hS : ∀ d x, btS NW TO TVa (d+1) x
    = btS NW TO TVa d (btKidL NB NS d x) + btS NW TO TVa d (btKidR NB NS d x) := by
  intro d x
  obtain ⟨base, sel, v⟩ := x
  have hpow : (2:Nat)^(d+1) = 2^d + 2^d := by rw [pow_succ]; omega
  have hL : (∑ k ∈ Finset.range (2^d), popcN (TVa (TO + v + (2^d + k))) NW)
      = ∑ k ∈ Finset.range (2^d), popcN (TVa (TO + (v + 2^d) + k)) NW :=
    Finset.sum_congr rfl (fun m _ => by congr 2; omega)
  simp only [btS, btKidL, btKidR, cost_add_eq, Cost.mk.injEq]
  refine ⟨trivial, trivial, ?_, trivial, trivial⟩
  rw [hpow, sum_range_split, hL, Nat.add_comm]

/-- ⚠ the REVERSED tree visits the same two children in the opposite order, so its split is the
    direct one — no `add_comm`. -/
theorem bt_hS_rev : ∀ d x, btS NW TO TVa (d+1) x
    = btS NW TO TVa d (btKidR NB NS d x) + btS NW TO TVa d (btKidL NB NS d x) := by
  intro d x
  rw [bt_hS NB NS NW TO TVa d x]
  -- ⚠ `Nat.add_comm` does NOT apply: this is `Cost` addition, and it commutes FIELDWISE.
  simp only [cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-! ### §5.2 THE NODE'S CELLS, NAMED -/

abbrev btCCX (d base sel : Nat) : Circ :=
  Circ.CCX (GExpr.lit sel) (GExpr.add (GExpr.lit AB) (GExpr.mul (GExpr.lit AS) (GExpr.lit d)))
    (GExpr.add (GExpr.lit NB) (GExpr.mul (GExpr.lit NS) (GExpr.lit base)))

abbrev btCX1 (base sel : Nat) : Circ :=
  Circ.CX (GExpr.lit sel)
    (GExpr.add (GExpr.lit NB)
      (GExpr.mul (GExpr.lit NS) (GExpr.add (GExpr.lit base) (GExpr.lit 1))))

abbrev btCX2 (base : Nat) : Circ :=
  Circ.CX (GExpr.add (GExpr.lit NB) (GExpr.mul (GExpr.lit NS) (GExpr.lit base)))
    (GExpr.add (GExpr.lit NB)
      (GExpr.mul (GExpr.lit NS) (GExpr.add (GExpr.lit base) (GExpr.lit 1))))

/-- the LEFT recursive call AS THE BODY WRITES IT. -/
abbrev btRecL (nm : String) (d base sel v : Nat) : Circ :=
  Circ.call nm
    [GExpr.sub (GExpr.lit (d+1)) (GExpr.lit 1), GExpr.sub (GExpr.lit d) (GExpr.lit 1),
     GExpr.add (GExpr.lit base) (GExpr.lit 2),
     GExpr.add (GExpr.lit NB) (GExpr.mul (GExpr.lit NS) (GExpr.lit base)),
     GExpr.add (GExpr.lit v) (GExpr.pow (GExpr.lit 2) (GExpr.lit d)),
     GExpr.lit AB, GExpr.lit AS, GExpr.lit WB, GExpr.lit WS, GExpr.lit NB, GExpr.lit NS,
     GExpr.lit NW, GExpr.lit TO] MapExpr.idM

abbrev btRecR (nm : String) (d base sel v : Nat) : Circ :=
  Circ.call nm
    [GExpr.sub (GExpr.lit (d+1)) (GExpr.lit 1), GExpr.sub (GExpr.lit d) (GExpr.lit 1),
     GExpr.add (GExpr.lit base) (GExpr.pow (GExpr.lit 2) (GExpr.lit (d+1))),
     GExpr.add (GExpr.lit NB)
       (GExpr.mul (GExpr.lit NS) (GExpr.add (GExpr.lit base) (GExpr.lit 1))),
     GExpr.lit v,
     GExpr.lit AB, GExpr.lit AS, GExpr.lit WB, GExpr.lit WS, GExpr.lit NB, GExpr.lit NS,
     GExpr.lit NW, GExpr.lit TO] MapExpr.idM

theorem btL_norm (g d base sel v : Nat) :
    elabAt bqG aenv (g+1) env (btRecL AB AS WB WS NB NS NW TO "bqTree" d base sel v)
      = elabAt bqG aenv (g+1) env
          (Circ.call "bqTree"
            (btArgs AB AS WB WS NB NS NW TO d (btKidL NB NS d (base, sel, v)))
            MapExpr.idM) := rfl

theorem btR_norm (g d base sel v : Nat) :
    elabAt bqG aenv (g+1) env (btRecR AB AS WB WS NB NS NW TO "bqTree" d base sel v)
      = elabAt bqG aenv (g+1) env
          (Circ.call "bqTree"
            (btArgs AB AS WB WS NB NS NW TO d (btKidR NB NS d (base, sel, v)))
            MapExpr.idM) := rfl

theorem btLR_norm (g d base sel v : Nat) :
    elabAt bqG aenv (g+1) env (btRecL AB AS WB WS NB NS NW TO "bqTreeRev" d base sel v)
      = elabAt bqG aenv (g+1) env
          (Circ.call "bqTreeRev"
            (btArgs AB AS WB WS NB NS NW TO d (btKidL NB NS d (base, sel, v)))
            MapExpr.idM) := rfl

theorem btRR_norm (g d base sel v : Nat) :
    elabAt bqG aenv (g+1) env (btRecR AB AS WB WS NB NS NW TO "bqTreeRev" d base sel v)
      = elabAt bqG aenv (g+1) env
          (Circ.call "bqTreeRev"
            (btArgs AB AS WB WS NB NS NW TO d (btKidR NB NS d (base, sel, v)))
            MapExpr.idM) := rfl

/-! ### §5.3 THE TWO CIRCUIT OBLIGATIONS FOR `bqTree` -/

theorem bt_h0 (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b)) :
    ∀ f x, btThr 0 ≤ f →
      (btC AB AS WB WS NB NS NW TO aenv env 0 f x).costN? 0 env aenv
        = some (btS NW TO TVa 0 x) := by
  intro f x hf
  obtain ⟨base, sel, v⟩ := x
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 6 := ⟨f - 6, by simp only [btThr] at hf; omega⟩
  have hleaf := bqLeafCopy_cost_G g env aenv (GExpr.lit sel) (GExpr.lit WB) (GExpr.lit WS)
    (GExpr.lit NW) (GExpr.lit v) (GExpr.lit TO) (TVa (TO + v)) (fun e => hTa TO v e)
  show (elabAt bqG aenv (g+4) env
      (Circ.call "bqLeafCopy"
        [GExpr.lit sel, GExpr.lit WB, GExpr.lit WS, GExpr.lit NW, GExpr.lit v,
         GExpr.lit TO] MapExpr.idM)).costN? 0 env aenv = _
  refine Eq.trans hleaf ?_
  simp only [btS, Option.some.injEq, Cost.mk.injEq]
  refine ⟨trivial, trivial, ?_, trivial, trivial⟩
  simp only [pow_zero, Finset.sum_range_one, Nat.add_zero]
  rfl

theorem bt_hs : ∀ d f x (a b : Cost), btThr (d+1) ≤ f →
    (btC AB AS WB WS NB NS NW TO aenv env d (f - 6) (btKidL NB NS d x)).costN? 0 env aenv
      = some a →
    (btC AB AS WB WS NB NS NW TO aenv env d (f - 6) (btKidR NB NS d x)).costN? 0 env aenv
      = some b →
    (btC AB AS WB WS NB NS NW TO aenv env (d+1) f x).costN? 0 env aenv
      = some (btP + (a + b)) := by
  intro d f x a b hf ha hb
  obtain ⟨base, sel, v⟩ := x
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 7 := ⟨f - 7, by simp only [btThr] at hf; omega⟩
  have h6 : g + 7 - 6 = g + 1 := by omega
  rw [h6] at ha hb
  have hA : Circ.cost? env aenv
      (elabAt bqG aenv (g+1) env (btRecL AB AS WB WS NB NS NW TO "bqTree" d base sel v))
      = some a := by
    rw [btL_norm AB AS WB WS NB NS NW TO aenv env g d base sel v]; exact ha
  have hB : Circ.cost? env aenv
      (elabAt bqG aenv (g+1) env (btRecR AB AS WB WS NB NS NW TO "bqTree" d base sel v))
      = some b := by
    rw [btR_norm AB AS WB WS NB NS NW TO aenv env g d base sel v]; exact hb
  have hc : Circ.cost? env aenv (elabAt bqG aenv (g+4) env (btCCX AB AS NB NS d base sel))
      = some ({ t := 7, toff := 1 } : Cost) := rfl
  have hx1 : Circ.cost? env aenv (elabAt bqG aenv (g+3) env (btCX1 NB NS base sel))
      = some ({ cliff := 1 } : Cost) := rfl
  have hx2 : Circ.cost? env aenv (elabAt bqG aenv (g+2) env (btCX2 NB NS base))
      = some ({ cliff := 1 } : Cost) := rfl
  show (Circ.seq (elabAt bqG aenv (g+4) env (btCCX AB AS NB NS d base sel))
        (Circ.seq (elabAt bqG aenv (g+3) env (btCX1 NB NS base sel))
          (Circ.seq (elabAt bqG aenv (g+2) env (btCX2 NB NS base))
            (Circ.seq
              (elabAt bqG aenv (g+1) env (btRecL AB AS WB WS NB NS NW TO "bqTree" d base sel v))
              (elabAt bqG aenv (g+1) env
                (btRecR AB AS WB WS NB NS NW TO "bqTree" d base sel v)))))).costN? 0 env aenv = _
  refine Eq.trans (cost_seq hc (cost_seq hx1 (cost_seq hx2 (cost_seq hA hB)))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, btP]
  and_intros <;> first | trivial | omega

/-- §5.4 ★★★★★★ **`bqTree`, PRICED AT EVERY DEPTH AND EVERY ADEQUATE FUEL.** -/
theorem bqTree_cost (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (d f base sel v : Nat) (hf : 6*d + 6 ≤ f) :
    Circ.cost? env aenv (elabAt bqG aenv f env
        (Circ.call "bqTree" (btArgs AB AS WB WS NB NS NW TO d (base, sel, v)) MapExpr.idM))
      = some (scale (2^d - 1) btP + btS NW TO TVa d (base, sel, v)) :=
  cost_selfrec_binary_leafsum_fueled (btC AB AS WB WS NB NS NW TO aenv env) btP
    (btS NW TO TVa) (btKidL NB NS) (btKidR NB NS) 6 6 btThr
    (bt_h0 AB AS WB WS NB NS NW TO TVa aenv env hTa) (bt_hS NB NS NW TO TVa)
    (bt_hs AB AS WB WS NB NS NW TO aenv env)
    (fun _ _ h => by simp only [btThr] at h ⊢; omega) d f (base, sel, v) hf

/-! ### §5.5 THE SAME TWO OBLIGATIONS FOR `bqTreeRev` — children FIRST, and at DIFFERENT fuels -/

theorem btr_h0 (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b)) :
    ∀ f x, btThrR 0 ≤ f →
      (btCR AB AS WB WS NB NS NW TO aenv env 0 f x).costN? 0 env aenv
        = some (btS NW TO TVa 0 x) := by
  intro f x hf
  obtain ⟨base, sel, v⟩ := x
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 6 := ⟨f - 6, by simp only [btThrR] at hf; omega⟩
  have hleaf := bqLeafCopyRev_cost_G g env aenv (GExpr.lit sel) (GExpr.lit WB) (GExpr.lit WS)
    (GExpr.lit NW) (GExpr.lit v) (GExpr.lit TO) (TVa (TO + v)) (fun e => hTa TO v e)
  show (elabAt bqG aenv (g+4) env
      (Circ.call "bqLeafCopyRev"
        [GExpr.lit sel, GExpr.lit WB, GExpr.lit WS, GExpr.lit NW, GExpr.lit v,
         GExpr.lit TO] MapExpr.idM)).costN? 0 env aenv = _
  refine Eq.trans hleaf ?_
  simp only [btS, Option.some.injEq, Cost.mk.injEq]
  refine ⟨trivial, trivial, ?_, trivial, trivial⟩
  simp only [pow_zero, Finset.sum_range_one, Nat.add_zero]
  rfl

theorem btr_hs : ∀ d f x (a b : Cost), btThrR (d+1) ≤ f →
    (btCR AB AS WB WS NB NS NW TO aenv env d (f - 3) (btKidR NB NS d x)).costN? 0 env aenv
      = some a →
    (btCR AB AS WB WS NB NS NW TO aenv env d (f - 4) (btKidL NB NS d x)).costN? 0 env aenv
      = some b →
    (btCR AB AS WB WS NB NS NW TO aenv env (d+1) f x).costN? 0 env aenv
      = some (btP + (a + b)) := by
  intro d f x a b hf ha hb
  obtain ⟨base, sel, v⟩ := x
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 7 := ⟨f - 7, by simp only [btThrR] at hf; omega⟩
  have h3 : g + 7 - 3 = g + 4 := by omega
  have h4 : g + 7 - 4 = g + 3 := by omega
  rw [h3] at ha
  rw [h4] at hb
  have hA : Circ.cost? env aenv
      (elabAt bqG aenv (g+4) env (btRecR AB AS WB WS NB NS NW TO "bqTreeRev" d base sel v))
      = some a := by
    rw [btRR_norm AB AS WB WS NB NS NW TO aenv env (g+3) d base sel v]; exact ha
  have hB : Circ.cost? env aenv
      (elabAt bqG aenv (g+3) env (btRecL AB AS WB WS NB NS NW TO "bqTreeRev" d base sel v))
      = some b := by
    rw [btLR_norm AB AS WB WS NB NS NW TO aenv env (g+2) d base sel v]; exact hb
  have hx2 : Circ.cost? env aenv (elabAt bqG aenv (g+2) env (btCX2 NB NS base))
      = some ({ cliff := 1 } : Cost) := rfl
  have hx1 : Circ.cost? env aenv (elabAt bqG aenv (g+1) env (btCX1 NB NS base sel))
      = some ({ cliff := 1 } : Cost) := rfl
  have hc : Circ.cost? env aenv (elabAt bqG aenv (g+1) env (btCCX AB AS NB NS d base sel))
      = some ({ t := 7, toff := 1 } : Cost) := rfl
  show (Circ.seq
        (elabAt bqG aenv (g+4) env (btRecR AB AS WB WS NB NS NW TO "bqTreeRev" d base sel v))
        (Circ.seq
          (elabAt bqG aenv (g+3) env (btRecL AB AS WB WS NB NS NW TO "bqTreeRev" d base sel v))
          (Circ.seq (elabAt bqG aenv (g+2) env (btCX2 NB NS base))
            (Circ.seq (elabAt bqG aenv (g+1) env (btCX1 NB NS base sel))
              (elabAt bqG aenv (g+1) env
                (btCCX AB AS NB NS d base sel)))))).costN? 0 env aenv = _
  refine Eq.trans (cost_seq hA (cost_seq hB (cost_seq hx2 (cost_seq hx1 hc)))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, btP]
  and_intros <;> first | trivial | omega

/-- §5.6 ★★★★★★ **`bqTreeRev`, PRICED.**  ⚠ `kidR` is the FIRST child here, so the rule is
    instantiated with the sites SWAPPED and `hS` is the reversed split. -/
theorem bqTreeRev_cost (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (d f base sel v : Nat) (hf : 4*d + 6 ≤ f) :
    Circ.cost? env aenv (elabAt bqG aenv f env
        (Circ.call "bqTreeRev" (btArgs AB AS WB WS NB NS NW TO d (base, sel, v)) MapExpr.idM))
      = some (scale (2^d - 1) btP + btS NW TO TVa d (base, sel, v)) :=
  cost_selfrec_binary_leafsum_fueled (btCR AB AS WB WS NB NS NW TO aenv env) btP
    (btS NW TO TVa) (btKidR NB NS) (btKidL NB NS) 3 4 btThrR
    (btr_h0 AB AS WB WS NB NS NW TO TVa aenv env hTa) (bt_hS_rev NB NS NW TO TVa)
    (btr_hs AB AS WB WS NB NS NW TO aenv env)
    (fun _ _ h => by simp only [btThrR] at h ⊢; omega) d f (base, sel, v) hf

#print axioms bqTree_cost
#print axioms bqTreeRev_cost


/-! ## §6 ★★★★★★ THE FIVE COLUMNS — two trees, two reads, one lookup-add -/

/-- ★ `scale n btP` with the five keys exposed. -/
theorem scale_btP (n : Nat) :
    scale n btP = { t := 7*n, toff := n, cliff := 2*n, rot := 0, meas := 0 } := by
  simp [scale, Nat.mul_comm]

abbrev bt1 : SExpr := SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "d")) (SExpr.lit 1)

abbrev bn1 : SExpr := SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "nAddr")) (SExpr.lit 1)

/-- the tree's leaf summand — `popc(nWord, T[tOff + v + k])`.  ⚠ LEFT-NESTED: `(tOff + v) + k`. -/
abbrev btLeafE : SExpr :=
  SExpr.app "popc" [SExpr.var "nWord",
    SExpr.idx "T" (SExpr.add (SExpr.add (SExpr.var "tOff") (SExpr.var "v")) (SExpr.var "k"))]

abbrev btSum : SExpr := SExpr.sum "k" (SExpr.pow (SExpr.lit 2) (SExpr.var "d")) btLeafE

/-- the read's leaf summand — the tree's at `v = 0`, so the `v` is GONE from the expression. -/
abbrev brLeafE : SExpr :=
  SExpr.app "popc" [SExpr.var "nWord",
    SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "k"))]

abbrev brSum : SExpr := SExpr.sum "k" (SExpr.pow (SExpr.lit 2) (SExpr.var "nAddr")) brLeafE

/-- ⚠ `bqLookupAdd` writes the SAME sum with the binder `v`, not `k`. -/
abbrev blLeafE : SExpr :=
  SExpr.app "popc" [SExpr.var "nWord",
    SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]

abbrev blSum : SExpr := SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "nAddr")) blLeafE

theorem v_btSum (F : Nat) (c : Ctx) (Dv NWv TOv Vv : Nat) (TVa : Nat → Nat)
    (hd : c.lookupVar "d" = ((Dv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((Vv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    SExpr.evalF bqD (F+2) c btSum
      = (((∑ k ∈ Finset.range (2^Dv), popcN (TVa (TOv + Vv + k)) NWv : Nat)) : ℂ) := by
  have hbd : toN (SExpr.evalF bqD (F+2) c (SExpr.pow (SExpr.lit 2) (SExpr.var "d"))) = 2^Dv :=
    valN_toN (valN_pow bqD (F+2) c _ _ 2 Dv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd))
  have hpt : ∀ j, j < 2^Dv →
      SExpr.evalF bqD (F+2) (c.withVar "k" ((j : ℕ) : ℂ)) btLeafE
        = (((popcN (TVa (TOv + Vv + j)) NWv : Nat)) : ℂ) := by
    intro j _
    have hnw' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "nWord" = ((NWv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hnw
    have hto' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "tOff" = ((TOv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hto
    have hv' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "v" = ((Vv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hv
    have hk' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "k" = ((j : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hidx : SExpr.evalF bqD (F+1) (c.withVar "k" ((j : ℕ) : ℂ))
        (SExpr.idx "T" (SExpr.add (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))
          (SExpr.var "k")))
        = (((TVa (TOv + Vv + j) : Nat)) : ℂ) := by
      rw [evalF_idx_any,
        valN_toN (valN_add bqD (F+1) _ _ _ (TOv + Vv) j
          (valN_add bqD (F+1) _ _ _ TOv Vv (valN_var _ _ _ _ _ hto') (valN_var _ _ _ _ _ hv'))
          (valN_var _ _ _ _ _ hk'))]
      simpa [Ctx.withVar] using hTc (TOv + Vv + j)
    exact popc_value_gen bqD bq_popc_lookup bq_bit_lookup F _ _ _ NWv _
      (valN_var _ _ _ _ _ hnw') hidx
  rw [evalF_sum_nat bqD (F+2) c "k" _ _ (2^Dv)
        (fun j => popcN (TVa (TOv + Vv + j)) NWv) hbd hpt, list_range_map_sum]

theorem v_brSum (F : Nat) (c : Ctx) (NAv NWv TOv : Nat) (TVa : Nat → Nat)
    (hna : c.lookupVar "nAddr" = ((NAv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    SExpr.evalF bqD (F+2) c brSum
      = (((∑ k ∈ Finset.range (2^NAv), popcN (TVa (TOv + k)) NWv : Nat)) : ℂ) := by
  have hbd : toN (SExpr.evalF bqD (F+2) c (SExpr.pow (SExpr.lit 2) (SExpr.var "nAddr")))
      = 2^NAv :=
    valN_toN (valN_pow bqD (F+2) c _ _ 2 NAv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hna))
  have hpt : ∀ j, j < 2^NAv →
      SExpr.evalF bqD (F+2) (c.withVar "k" ((j : ℕ) : ℂ)) brLeafE
        = (((popcN (TVa (TOv + j)) NWv : Nat)) : ℂ) := by
    intro j _
    have hnw' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "nWord" = ((NWv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hnw
    have hto' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "tOff" = ((TOv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hto
    have hk' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "k" = ((j : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hidx : SExpr.evalF bqD (F+1) (c.withVar "k" ((j : ℕ) : ℂ))
        (SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "k")))
        = (((TVa (TOv + j) : Nat)) : ℂ) := by
      rw [evalF_idx_any,
        valN_toN (valN_add bqD (F+1) _ _ _ TOv j (valN_var _ _ _ _ _ hto')
          (valN_var _ _ _ _ _ hk'))]
      simpa [Ctx.withVar] using hTc (TOv + j)
    exact popc_value_gen bqD bq_popc_lookup bq_bit_lookup F _ _ _ NWv _
      (valN_var _ _ _ _ _ hnw') hidx
  rw [evalF_sum_nat bqD (F+2) c "k" _ _ (2^NAv)
        (fun j => popcN (TVa (TOv + j)) NWv) hbd hpt, list_range_map_sum]

theorem v_blSum (F : Nat) (c : Ctx) (NAv NWv TOv : Nat) (TVa : Nat → Nat)
    (hna : c.lookupVar "nAddr" = ((NAv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    SExpr.evalF bqD (F+2) c blSum
      = (((∑ k ∈ Finset.range (2^NAv), popcN (TVa (TOv + k)) NWv : Nat)) : ℂ) := by
  have hbd : toN (SExpr.evalF bqD (F+2) c (SExpr.pow (SExpr.lit 2) (SExpr.var "nAddr")))
      = 2^NAv :=
    valN_toN (valN_pow bqD (F+2) c _ _ 2 NAv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hna))
  have hpt : ∀ j, j < 2^NAv →
      SExpr.evalF bqD (F+2) (c.withVar "v" ((j : ℕ) : ℂ)) blLeafE
        = (((popcN (TVa (TOv + j)) NWv : Nat)) : ℂ) := by
    intro j _
    have hnw' : (c.withVar "v" ((j : ℕ) : ℂ)).lookupVar "nWord" = ((NWv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hnw
    have hto' : (c.withVar "v" ((j : ℕ) : ℂ)).lookupVar "tOff" = ((TOv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hto
    have hv' : (c.withVar "v" ((j : ℕ) : ℂ)).lookupVar "v" = ((j : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hidx : SExpr.evalF bqD (F+1) (c.withVar "v" ((j : ℕ) : ℂ))
        (SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v")))
        = (((TVa (TOv + j) : Nat)) : ℂ) := by
      rw [evalF_idx_any,
        valN_toN (valN_add bqD (F+1) _ _ _ TOv j (valN_var _ _ _ _ _ hto')
          (valN_var _ _ _ _ _ hv'))]
      simpa [Ctx.withVar] using hTc (TOv + j)
    exact popc_value_gen bqD bq_popc_lookup bq_bit_lookup F _ _ _ NWv _
      (valN_var _ _ _ _ _ hnw') hidx
  rw [evalF_sum_nat bqD (F+2) c "v" _ _ (2^NAv)
        (fun j => popcN (TVa (TOv + j)) NWv) hbd hpt, list_range_map_sum]

/-! ### §6a `bqTree` and `bqTreeRev` — the two tree columns -/

qparmspec_def rBT from "FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog" for "bqTree"

qparmspec_def rBTR from "FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog" for "bqTreeRev"

theorem bqTree_resource_is_the_parse :
    rBT.resource
      = [(ResKey.toffoli, bt1), (ResKey.t, SExpr.mul (SExpr.lit 7) bt1),
         (ResKey.clifford, SExpr.add (SExpr.mul (SExpr.lit 2) bt1) btSum),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem bqTreeRev_resource_is_the_parse :
    rBTR.resource
      = [(ResKey.toffoli, bt1), (ResKey.t, SExpr.mul (SExpr.lit 7) bt1),
         (ResKey.clifford, SExpr.add (SExpr.mul (SExpr.lit 2) bt1) btSum),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem bqTree_resource_is_not_empty : rBT.resource ≠ [] := by
  rw [bqTree_resource_is_the_parse]; simp

theorem bqTreeRev_resource_is_not_empty : rBTR.resource ≠ [] := by
  rw [bqTreeRev_resource_is_the_parse]; simp

theorem v_bt1 (F : Nat) (c : Ctx) (Dv m : Nat) (hd : c.lookupVar "d" = ((Dv : ℕ) : ℂ)) :
    SExpr.evalF bqD F c (SExpr.mul (SExpr.lit m) bt1) = (((m * (2^Dv - 1) : Nat)) : ℂ) :=
  valN_mul bqD F c _ _ m (2^Dv - 1) (valN_lit _ _ _ _)
    (valN_sub bqD F c _ _ (2^Dv) 1
      (valN_pow bqD F c _ _ 2 Dv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd))
      (valN_lit _ _ _ _) Nat.one_le_two_pow)

theorem v_bt1' (F : Nat) (c : Ctx) (Dv : Nat) (hd : c.lookupVar "d" = ((Dv : ℕ) : ℂ)) :
    SExpr.evalF bqD F c bt1 = (((2^Dv - 1 : Nat)) : ℂ) :=
  valN_sub bqD F c _ _ (2^Dv) 1
    (valN_pow bqD F c _ _ 2 Dv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd))
    (valN_lit _ _ _ _) Nat.one_le_two_pow

/-- ★★★★★★ **THE TREE COLUMN.**  ⚠ Stated ONCE and used for BOTH trees: the two `resource` lines
    are the same expression, which is exactly the claim that an uncompute costs what the compute
    did. -/
theorem bqTree_specCostOK (F : Nat) (c : Ctx) (Dv NWv TOv Vv : Nat) (TVa : Nat → Nat)
    (hd : c.lookupVar "d" = ((Dv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((Vv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rBT bqD (F+2) c
      { t := 7*(2^Dv - 1), toff := 2^Dv - 1,
        cliff := 2*(2^Dv - 1)
                   + (∑ k ∈ Finset.range (2^Dv), popcN (TVa (TOv + Vv + k)) NWv),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [bqTree_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2^Dv - 1) (v_bt1' (F+2) c Dv hd)
  · exact toI_of_natCast_eq (m := 7*(2^Dv - 1)) (v_bt1 (F+2) c Dv 7 hd)
  · exact toI_of_natCast_eq
      (m := 2*(2^Dv - 1) + (∑ k ∈ Finset.range (2^Dv), popcN (TVa (TOv + Vv + k)) NWv))
      (valN_add bqD (F+2) c _ _ (2*(2^Dv - 1)) _ (v_bt1 (F+2) c Dv 2 hd)
        (v_btSum F c Dv NWv TOv Vv TVa hd hnw hto hv hTc))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem bqTreeRev_specCostOK (F : Nat) (c : Ctx) (Dv NWv TOv Vv : Nat) (TVa : Nat → Nat)
    (hd : c.lookupVar "d" = ((Dv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((Vv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rBTR bqD (F+2) c
      { t := 7*(2^Dv - 1), toff := 2^Dv - 1,
        cliff := 2*(2^Dv - 1)
                   + (∑ k ∈ Finset.range (2^Dv), popcN (TVa (TOv + Vv + k)) NWv),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [bqTreeRev_resource_is_the_parse] at hmem
  exact bqTree_specCostOK F c Dv NWv TOv Vv TVa hd hnw hto hv hTc key val
    (by rw [bqTree_resource_is_the_parse]; exact hmem)

theorem bqTree_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (Dv NWv TOv Vv : Nat)
    (TVa : Nat → Nat)
    (hd : c.lookupVar "d" = ((Dv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((Vv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ 2*(2^Dv - 1)
            + (∑ j ∈ Finset.range (2^Dv), popcN (TVa (TOv + Vv + j)) NWv)) :
    ¬ specCostOK rBT bqD (F+2) c k := by
  intro h
  have hc := bqTree_specCostOK F c Dv NWv TOv Vv TVa hd hnw hto hv hTc
  have hmem : (ResKey.clifford, SExpr.add (SExpr.mul (SExpr.lit 2) bt1) btSum) ∈ rBT.resource := by
    rw [bqTree_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- ⚠ INHABITED at `(d, nWord, tOff, v) = (2, 4, 0, 0)` over `[5,3,9,14]`:
    `2·3 + (2+2+2+3) = 15`. -/
theorem the_measured_bqTree :
    2*(2^2 - 1) + (∑ k ∈ Finset.range (2^2), popcN ([5,3,9,14].getD (0 + 0 + k) 0) 4) = 15 := by
  decide

/-! ### §6b `bqRead` / `bqReadRev` — the tree at the ROOT -/

qparmspec_def rBR from "FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog" for "bqRead"

qparmspec_def rBRR from "FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog" for "bqReadRev"

theorem bqRead_resource_is_the_parse :
    rBR.resource
      = [(ResKey.toffoli, bn1), (ResKey.t, SExpr.mul (SExpr.lit 7) bn1),
         (ResKey.clifford, SExpr.add (SExpr.mul (SExpr.lit 2) bn1) brSum),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem bqReadRev_resource_is_the_parse :
    rBRR.resource
      = [(ResKey.toffoli, bn1), (ResKey.t, SExpr.mul (SExpr.lit 7) bn1),
         (ResKey.clifford, SExpr.add (SExpr.mul (SExpr.lit 2) bn1) brSum),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem bqRead_resource_is_not_empty : rBR.resource ≠ [] := by
  rw [bqRead_resource_is_the_parse]; simp

theorem bqReadRev_resource_is_not_empty : rBRR.resource ≠ [] := by
  rw [bqReadRev_resource_is_the_parse]; simp

/-- ⚠ `substE` leaves `nAddr - 1` UNEVALUATED, so the root call arrives as `sub (lit NA) (lit 1)`
    while the family is written at `lit (NA - 1)`.  One peel on each side. -/
theorem btRoot_norm (g NA root : Nat) :
    elabAt bqG aenv (g+1) env
        (Circ.call "bqTree"
          [GExpr.lit NA, GExpr.sub (GExpr.lit NA) (GExpr.lit 1), GExpr.lit 0, GExpr.lit root,
           GExpr.lit 0, GExpr.lit AB, GExpr.lit AS, GExpr.lit WB, GExpr.lit WS, GExpr.lit NB,
           GExpr.lit NS, GExpr.lit NW, GExpr.lit TO] MapExpr.idM)
      = elabAt bqG aenv (g+1) env
          (Circ.call "bqTree" (btArgs AB AS WB WS NB NS NW TO NA (0, root, 0))
            MapExpr.idM) := rfl

theorem btRootRev_norm (g NA root : Nat) :
    elabAt bqG aenv (g+1) env
        (Circ.call "bqTreeRev"
          [GExpr.lit NA, GExpr.sub (GExpr.lit NA) (GExpr.lit 1), GExpr.lit 0, GExpr.lit root,
           GExpr.lit 0, GExpr.lit AB, GExpr.lit AS, GExpr.lit WB, GExpr.lit WS, GExpr.lit NB,
           GExpr.lit NS, GExpr.lit NW, GExpr.lit TO] MapExpr.idM)
      = elabAt bqG aenv (g+1) env
          (Circ.call "bqTreeRev" (btArgs AB AS WB WS NB NS NW TO NA (0, root, 0))
            MapExpr.idM) := rfl

/-- the read's own arguments — ten of them. -/
abbrev brArgs (NA root : Nat) : List GExpr :=
  [GExpr.lit NA, GExpr.lit NW, GExpr.lit AB, GExpr.lit AS, GExpr.lit WB, GExpr.lit WS,
   GExpr.lit NB, GExpr.lit NS, GExpr.lit root, GExpr.lit TO]

theorem bqRead_cost (TVa : Nat → Nat)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (NA f root : Nat) (hf : 6*NA + 7 ≤ f) :
    Circ.cost? env aenv (elabAt bqG aenv f env
        (Circ.call "bqRead" (brArgs AB AS WB WS NB NS NW TO NA root) MapExpr.idM))
      = some (scale (2^NA - 1) btP + btS NW TO TVa NA (0, root, 0)) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [FormalRV.QParam.elab_call_idM (genv := bqG) (aenv := aenv) (f := g+1) (env := env)
        (n := "bqRead") rfl (brArgs AB AS WB WS NB NS NW TO NA root) rfl]
  rw [show (Circ.substE _ _ : Circ)
      = Circ.call "bqTree"
          [GExpr.lit NA, GExpr.sub (GExpr.lit NA) (GExpr.lit 1), GExpr.lit 0, GExpr.lit root,
           GExpr.lit 0, GExpr.lit AB, GExpr.lit AS, GExpr.lit WB, GExpr.lit WS, GExpr.lit NB,
           GExpr.lit NS, GExpr.lit NW, GExpr.lit TO] MapExpr.idM from rfl]
  rw [btRoot_norm AB AS WB WS NB NS NW TO aenv env g NA root]
  exact bqTree_cost AB AS WB WS NB NS NW TO TVa aenv env hTa NA (g+1) 0 root 0 (by omega)

theorem bqReadRev_cost (TVa : Nat → Nat)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (NA f root : Nat) (hf : 4*NA + 7 ≤ f) :
    Circ.cost? env aenv (elabAt bqG aenv f env
        (Circ.call "bqReadRev" (brArgs AB AS WB WS NB NS NW TO NA root) MapExpr.idM))
      = some (scale (2^NA - 1) btP + btS NW TO TVa NA (0, root, 0)) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [FormalRV.QParam.elab_call_idM (genv := bqG) (aenv := aenv) (f := g+1) (env := env)
        (n := "bqReadRev") rfl (brArgs AB AS WB WS NB NS NW TO NA root) rfl]
  rw [show (Circ.substE _ _ : Circ)
      = Circ.call "bqTreeRev"
          [GExpr.lit NA, GExpr.sub (GExpr.lit NA) (GExpr.lit 1), GExpr.lit 0, GExpr.lit root,
           GExpr.lit 0, GExpr.lit AB, GExpr.lit AS, GExpr.lit WB, GExpr.lit WS, GExpr.lit NB,
           GExpr.lit NS, GExpr.lit NW, GExpr.lit TO] MapExpr.idM from rfl]
  rw [btRootRev_norm AB AS WB WS NB NS NW TO aenv env g NA root]
  exact bqTreeRev_cost AB AS WB WS NB NS NW TO TVa aenv env hTa NA (g+1) 0 root 0 (by omega)

theorem v_bn1 (F : Nat) (c : Ctx) (NAv m : Nat) (hna : c.lookupVar "nAddr" = ((NAv : ℕ) : ℂ)) :
    SExpr.evalF bqD F c (SExpr.mul (SExpr.lit m) bn1) = (((m * (2^NAv - 1) : Nat)) : ℂ) :=
  valN_mul bqD F c _ _ m (2^NAv - 1) (valN_lit _ _ _ _)
    (valN_sub bqD F c _ _ (2^NAv) 1
      (valN_pow bqD F c _ _ 2 NAv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hna))
      (valN_lit _ _ _ _) Nat.one_le_two_pow)

theorem v_bn1' (F : Nat) (c : Ctx) (NAv : Nat) (hna : c.lookupVar "nAddr" = ((NAv : ℕ) : ℂ)) :
    SExpr.evalF bqD F c bn1 = (((2^NAv - 1 : Nat)) : ℂ) :=
  valN_sub bqD F c _ _ (2^NAv) 1
    (valN_pow bqD F c _ _ 2 NAv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hna))
    (valN_lit _ _ _ _) Nat.one_le_two_pow

theorem bqRead_specCostOK (F : Nat) (c : Ctx) (NAv NWv TOv : Nat) (TVa : Nat → Nat)
    (hna : c.lookupVar "nAddr" = ((NAv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rBR bqD (F+2) c
      { t := 7*(2^NAv - 1), toff := 2^NAv - 1,
        cliff := 2*(2^NAv - 1) + (∑ k ∈ Finset.range (2^NAv), popcN (TVa (TOv + k)) NWv),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [bqRead_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2^NAv - 1) (v_bn1' (F+2) c NAv hna)
  · exact toI_of_natCast_eq (m := 7*(2^NAv - 1)) (v_bn1 (F+2) c NAv 7 hna)
  · exact toI_of_natCast_eq
      (m := 2*(2^NAv - 1) + (∑ k ∈ Finset.range (2^NAv), popcN (TVa (TOv + k)) NWv))
      (valN_add bqD (F+2) c _ _ (2*(2^NAv - 1)) _ (v_bn1 (F+2) c NAv 2 hna)
        (v_brSum F c NAv NWv TOv TVa hna hnw hto hTc))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem bqReadRev_specCostOK (F : Nat) (c : Ctx) (NAv NWv TOv : Nat) (TVa : Nat → Nat)
    (hna : c.lookupVar "nAddr" = ((NAv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rBRR bqD (F+2) c
      { t := 7*(2^NAv - 1), toff := 2^NAv - 1,
        cliff := 2*(2^NAv - 1) + (∑ k ∈ Finset.range (2^NAv), popcN (TVa (TOv + k)) NWv),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [bqReadRev_resource_is_the_parse] at hmem
  exact bqRead_specCostOK F c NAv NWv TOv TVa hna hnw hto hTc key val
    (by rw [bqRead_resource_is_the_parse]; exact hmem)

theorem bqRead_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (NAv NWv TOv : Nat) (TVa : Nat → Nat)
    (hna : c.lookupVar "nAddr" = ((NAv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ 2*(2^NAv - 1) + (∑ j ∈ Finset.range (2^NAv), popcN (TVa (TOv + j)) NWv)) :
    ¬ specCostOK rBR bqD (F+2) c k := by
  intro h
  have hc := bqRead_specCostOK F c NAv NWv TOv TVa hna hnw hto hTc
  have hmem : (ResKey.clifford, SExpr.add (SExpr.mul (SExpr.lit 2) bn1) brSum) ∈ rBR.resource := by
    rw [bqRead_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-! ### §6c `bqLookupAdd` — read, add, un-read -/

qparmspec_def rBL from "FormalRV/Arithmetic/BabbushQROM/babbushqrom.prog" for "bqLookupAdd"

theorem bqLookupAdd_resource_is_the_parse :
    rBL.resource
      = [(ResKey.toffoli,
           SExpr.add (SExpr.mul (SExpr.lit 2) bn1) (SExpr.mul (SExpr.lit 2) (SExpr.var "addWidth"))),
         (ResKey.t,
           SExpr.add (SExpr.mul (SExpr.lit 14) bn1)
             (SExpr.mul (SExpr.lit 14) (SExpr.var "addWidth"))),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add (SExpr.mul (SExpr.lit 4) bn1) (SExpr.mul (SExpr.lit 2) blSum))
             (SExpr.mul (SExpr.lit 4) (SExpr.var "addWidth"))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem bqLookupAdd_resource_is_not_empty : rBL.resource ≠ [] := by
  rw [bqLookupAdd_resource_is_the_parse]; simp

theorem bqLookupAdd_cost (TVa : Nat → Nat)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (NA f root AW QS : Nat) (hf : 6*NA + 12 ≤ f) :
    Circ.cost? env aenv (elabAt bqG aenv f env
        (Circ.call "bqLookupAdd"
          (brArgs AB AS WB WS NB NS NW TO NA root ++ [GExpr.lit AW, GExpr.lit QS])
          MapExpr.idM))
      = some { t := 14*(2^NA - 1) + 14*AW, toff := 2*(2^NA - 1) + 2*AW,
               cliff := 4*(2^NA - 1)
                          + 2*(∑ k ∈ Finset.range (2^NA), popcN (TVa (TO + k)) NW) + 4*AW,
               rot := 0, meas := 0 } := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 12 := ⟨f - 12, by omega⟩
  have hR1 := bqRead_cost AB AS WB WS NB NS NW TO aenv env TVa hTa NA (g+10) root (by omega)
  have hR2 := bqReadRev_cost AB AS WB WS NB NS NW TO aenv env TVa hTa NA (g+9) root (by omega)
  have hA := ccAdder_cost AW QS g env env aenv
  show (Circ.seq
      (elabAt bqG aenv (g+10) env
        (Circ.call "bqRead" (brArgs AB AS WB WS NB NS NW TO NA root) MapExpr.idM))
      (Circ.seq
        (elabAt bqG aenv (g+9) env
          (Circ.call "ccAdder" [GExpr.lit AW, GExpr.lit QS] MapExpr.idM))
        (elabAt bqG aenv (g+9) env
          (Circ.call "bqReadRev" (brArgs AB AS WB WS NB NS NW TO NA root)
            MapExpr.idM)))).costN? 0 env aenv = _
  refine Eq.trans (cost_seq hR1 (cost_seq hA hR2)) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, scale_btP, btS, Nat.add_zero]
  and_intros <;> first | trivial | ring | omega

theorem v_bl (F : Nat) (c : Ctx) (NAv NWv TOv AWv : Nat) (TVa : Nat → Nat)
    (hna : c.lookupVar "nAddr" = ((NAv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (haw : c.lookupVar "addWidth" = ((AWv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    SExpr.evalF bqD (F+2) c
        (SExpr.add
          (SExpr.add (SExpr.mul (SExpr.lit 4) bn1) (SExpr.mul (SExpr.lit 2) blSum))
          (SExpr.mul (SExpr.lit 4) (SExpr.var "addWidth")))
      = (((4*(2^NAv - 1)
            + 2*(∑ k ∈ Finset.range (2^NAv), popcN (TVa (TOv + k)) NWv) + 4*AWv : Nat)) : ℂ) :=
  valN_add bqD (F+2) c _ _
    (4*(2^NAv - 1) + 2*(∑ k ∈ Finset.range (2^NAv), popcN (TVa (TOv + k)) NWv)) (4*AWv)
    (valN_add bqD (F+2) c _ _ (4*(2^NAv - 1)) _ (v_bn1 (F+2) c NAv 4 hna)
      (valN_mul bqD (F+2) c _ _ 2 _ (valN_lit _ _ _ _)
        (v_blSum F c NAv NWv TOv TVa hna hnw hto hTc)))
    (valN_mul bqD (F+2) c _ _ 4 AWv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ haw))

theorem bqLookupAdd_specCostOK (F : Nat) (c : Ctx) (NAv NWv TOv AWv : Nat) (TVa : Nat → Nat)
    (hna : c.lookupVar "nAddr" = ((NAv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (haw : c.lookupVar "addWidth" = ((AWv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rBL bqD (F+2) c
      { t := 14*(2^NAv - 1) + 14*AWv, toff := 2*(2^NAv - 1) + 2*AWv,
        cliff := 4*(2^NAv - 1)
                   + 2*(∑ k ∈ Finset.range (2^NAv), popcN (TVa (TOv + k)) NWv) + 4*AWv,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [bqLookupAdd_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*(2^NAv - 1) + 2*AWv)
      (valN_add bqD (F+2) c _ _ _ _ (v_bn1 (F+2) c NAv 2 hna)
        (valN_mul bqD (F+2) c _ _ 2 AWv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ haw)))
  · exact toI_of_natCast_eq (m := 14*(2^NAv - 1) + 14*AWv)
      (valN_add bqD (F+2) c _ _ _ _ (v_bn1 (F+2) c NAv 14 hna)
        (valN_mul bqD (F+2) c _ _ 14 AWv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ haw)))
  · exact toI_of_natCast_eq
      (m := 4*(2^NAv - 1)
              + 2*(∑ k ∈ Finset.range (2^NAv), popcN (TVa (TOv + k)) NWv) + 4*AWv)
      (v_bl F c NAv NWv TOv AWv TVa hna hnw hto haw hTc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem bqLookupAdd_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (NAv NWv TOv AWv : Nat)
    (TVa : Nat → Nat)
    (hna : c.lookupVar "nAddr" = ((NAv : ℕ) : ℂ)) (hnw : c.lookupVar "nWord" = ((NWv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (haw : c.lookupVar "addWidth" = ((AWv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ 4*(2^NAv - 1)
            + 2*(∑ j ∈ Finset.range (2^NAv), popcN (TVa (TOv + j)) NWv) + 4*AWv) :
    ¬ specCostOK rBL bqD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.add (SExpr.mul (SExpr.lit 4) bn1) (SExpr.mul (SExpr.lit 2) blSum))
        (SExpr.mul (SExpr.lit 4) (SExpr.var "addWidth"))) ∈ rBL.resource := by
    rw [bqLookupAdd_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  rw [← toI_of_natCast_eq
        (m := 4*(2^NAv - 1)
                + 2*(∑ k ∈ Finset.range (2^NAv), popcN (TVa (TOv + k)) NWv) + 4*AWv)
        (v_bl F c NAv NWv TOv AWv TVa hna hnw hto haw hTc)] at h1
  exact hk (by exact_mod_cast h1)

/-- ⚠ INHABITED at `(nAddr, nWord, tOff, addWidth) = (2, 4, 0, 3)` over `[5,3,9,14]`:
    `4·3 + 2·9 + 12 = 42`. -/
theorem the_measured_bqLookupAdd :
    4*(2^2 - 1) + 2*(∑ k ∈ Finset.range (2^2), popcN ([5,3,9,14].getD (0 + k) 0) 4) + 4*3
      = 42 := by decide

#print axioms bqRead_cost
#print axioms bqReadRev_cost
#print axioms bqLookupAdd_cost
#print axioms bqTree_specCostOK
#print axioms bqTreeRev_specCostOK
#print axioms bqRead_specCostOK
#print axioms bqReadRev_specCostOK
#print axioms bqLookupAdd_specCostOK
#print axioms bqLookupAdd_refutes_a_wrong_clifford

end FormalRV.QParamSpec.CorpusArithResourceBabbushQROM
