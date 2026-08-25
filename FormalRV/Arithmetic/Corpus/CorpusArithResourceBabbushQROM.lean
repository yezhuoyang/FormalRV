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

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CorpusRail

namespace FormalRV.QParamSpec.CorpusArithResourceBabbushQROM

open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popcBody popc_value_gen)
open FormalRV.QParamSpec.Grover (popcN sum_bitmask cost_unrollAsc_sum)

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
          show Nat.testBit (GExpr.eval (("j", k) :: env) aenv mask) _ = true
          rw [hm]; exact h) _ _]
    rfl
  · rw [if_neg h,
      FormalRV.QParam.elab_ite_false bqG aenv (F+1) (("j", k) :: env)
        (show (GPred.testBit mask (GExpr.var "j")).eval (("j", k) :: env) aenv = false from by
          show Nat.testBit (GExpr.eval (("j", k) :: env) aenv mask) _ = false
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
          show Nat.testBit (GExpr.eval (("j", k) :: env) aenv mask) _ = true
          rw [hm]; exact h) _ _]
    rfl
  · rw [if_neg h,
      FormalRV.QParam.elab_ite_false bqG aenv (F+1) (("j", k) :: env)
        (show (GPred.testBit mask
            (GExpr.sub (GExpr.sub (GExpr.lit NW) (GExpr.lit 1)) (GExpr.var "j"))).eval
              (("j", k) :: env) aenv = false from by
          show Nat.testBit (GExpr.eval (("j", k) :: env) aenv mask) _ = false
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

end FormalRV.QParamSpec.CorpusArithResourceBabbushQROM
