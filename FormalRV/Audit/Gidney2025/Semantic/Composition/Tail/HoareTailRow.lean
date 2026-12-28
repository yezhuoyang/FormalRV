import FormalRV.Audit.Gidney2025.Semantic.Composition.Tail.HoareTailRow.Lowering

/-!
# Pieces of the `tailAfterPrimes` row: lowering, requirements and window cells

This module supplies the pieces of Gidney2025's `tailAfterPrimes` row. It pins the parsed body
(`tail_defines`), lowers the first loop, the dlog readout loop and one window (`call_lower`),
decodes the row's `requires` and table law (`loop1_requires`, `tail_table`), and composes each
window's seven statements as cells triples (`mz_step`, `copy_core`). The writers `tailInput` and
`tailOutput` describe one basis member for the cell lemmas `input_cells` and `output_cells`; the
spectator-framed coherent row itself is proved in `TailFramedRow`.

## The unit

The unit runs the first loop once more at `tOff = P·primeStride` (its `gLoop1` callee row, consumed
as a cells triple with the tail's record bands riding), measures and resets the dlog rail (the
inlined `mzDescending` body), and then, window by window, copies the exponent window into the
address band, builds both power products, applies the record-conditioned phase flips (diagonal, so
invisible to the basis cells), releases both products into fresh records, and uncopies. Everything
after the first loop is a basis-cell composition (`Triple.seq`, `Triple.range`) of the callee rows'
cell readings; the record bands are pinned `|0⟩` in the row's `assumes` and consumed in address
order.

`HoareTailRow.Lowering` holds the first part of this development.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareTailRow

open FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom FormalRV.QParam
open FormalRV.QParam.GateLang
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some toBaseCom_X
  toBaseCom_measure toBaseCom_cif)
open ResourceProof (gDefs gGadgets gL1Req)
open HoareTailWindow (tailReq copyCall uncopyCall windowBody)
open ResourceProof (tailCopyWidth)
open HoareLoop1LookupContract (recordStride LoopLayout)
open HoareLoop1CopyCells (wordCells window registers)
open HoareAddNoCarry (dataCellsAt)
open HoareDlogTables (Tables)

/-! ## §8 The row's `requires`, decoded -/

/-- the row is stated at the first-loop contract's fuel (the callee row is consumed at it) -/
def tailFuel (F : Nat) (v : String → Nat) : Nat :=
  HoareLoop1LookupAgreement.fuel (F + v "W1" + 2) v

theorem tailFuel_eq (F : Nat) (v : String → Nat) :
    HoareLoop1Contract.fuel F (loopValues v) = tailFuel F v := rfl

structure Layout (v : String → Nat) : Prop where
  half_pos : 0 < v "w1" / 2
  half_pos' : 0 < v "w1" - v "w1" / 2
  adder_width : 2 ≤ v "D"
  windows_pos : 0 < v "W1"
  covers : v "m" ≤ v "W1" * v "w1"
  last_window : v "W1" * v "w1" < v "m" + v "w1"
  exp_dlog : v "expBase" + v "m" ≤ v "dlogBase"
  dlog_addr : v "dlogBase" + 3 * v "D" ≤ v "addrBase"
  addr_pp : v "addrBase" + v "w1" ≤ v "ppBase"
  pp_dim : v "ppBase" + 2 ^ v "w1" ≤ v "dim"
  records_fit : v "cb" + tailWidth v ≤ v "recTop"
  pp_top : v "ppBase" + 2 ^ v "w1" ≤ v "top"
  top_cb : v "top" ≤ v "cb"
  rec_dim : v "recTop" ≤ v "dim"
  off_zero : v "offL1" = 0

/-- the record-band width expression of the parsed row -/
def widthE : SExpr :=
  (((SExpr.var "cb").add ((SExpr.var "W1").mul HoareLoop1Contract.strideExpr)).add
    (SExpr.var "D")).add ((SExpr.var "W1").mul
      (((((SExpr.lit 2).pow ((SExpr.var "w1").fdiv (SExpr.lit 2))).add
        ((SExpr.lit 2).pow ((SExpr.var "w1").sub ((SExpr.var "w1").fdiv (SExpr.lit 2))))).sub
          (SExpr.var "w1")).sub (SExpr.lit 2)))

theorem width_value (f : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hD : 2 ≤ v "D") :
    SExpr.evalF gDefs f c widthE = ((v "cb" + tailWidth v : Nat) : ℂ) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have h1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hL : v "w1" / 2 < 2 ^ (v "w1" / 2) := Nat.lt_two_pow_self
  have hH : v "w1" - v "w1" / 2 < 2 ^ (v "w1" - v "w1" / 2) := Nat.lt_two_pow_self
  have hstride : SExpr.evalF gDefs f c HoareLoop1Contract.strideExpr = (recordStride v : ℂ) :=
    valN_sub _ _ _ _ _ _ 2 (evalF_add_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 (v "w1") (evalF_lit_any _ _ _ _) (vv "w1"))
        (vv "w1") (by omega))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv "D"))) (evalF_lit_any _ _ _ _)
        (by omega)
  have hrel : SExpr.evalF gDefs f c (((((SExpr.lit 2).pow ((SExpr.var "w1").fdiv (SExpr.lit 2))).add
      ((SExpr.lit 2).pow ((SExpr.var "w1").sub ((SExpr.var "w1").fdiv (SExpr.lit 2))))).sub
        (SExpr.var "w1")).sub (SExpr.lit 2)) = (relStride v : ℂ) := by
    have hd : SExpr.evalF gDefs f c ((SExpr.var "w1").fdiv (SExpr.lit 2)) = ((v "w1" / 2 : Nat) :
        ℂ) :=
      valN_fdiv _ _ _ _ _ _ 2 (vv "w1") (evalF_lit_any _ _ _ _) (by omega)
    exact valN_sub _ _ _ _ _ _ 2 (valN_sub _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hd)
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
          (valN_sub _ _ _ _ _ _ _ (vv "w1") hd (Nat.div_le_self _ _)))) (vv "w1") (by omega))
      (evalF_lit_any _ _ _ _) (by omega)
  have := evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (evalF_mul_nat _ _ _ _ _ _ _ (vv "W1") hstride))
    (vv "D")) (evalF_mul_nat _ _ _ _ _ _ _ (vv "W1") hrel)
  unfold widthE tailWidth
  rw [this]
  congr 1
  omega

theorem layout_of_requires (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs f c tailReq.requires) : Layout v := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any gDefs f c n
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ := hr
  have hD : 2 ≤ v "D" := le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "D") h3
  have hd : SExpr.evalF gDefs f c ((SExpr.var "w1").fdiv (SExpr.lit 2)) = ((v "w1" / 2 : Nat) :
      ℂ) :=
    valN_fdiv _ _ _ _ _ _ 2 (vv "w1") (lit 2) (by omega)
  refine ⟨lt_of_holds _ _ _ _ _ _ _ (lit 0) hd h1, ?_, hD, lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv
      "W1") h4,
    le_of_holds _ _ _ _ _ _ _ (vv "m") (evalF_mul_nat _ _ _ _ _ _ _ (vv "W1") (vv "w1")) h5,
    lt_of_holds _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (vv "W1") (vv "w1"))
      (evalF_add_nat _ _ _ _ _ _ _ (vv "m") (vv "w1")) h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "expBase") (vv "m"))
      (vv "dlogBase") h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (vv "D"))) (vv "addrBase") h8,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase") (vv "w1"))
      (vv "ppBase") h9,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase")
      (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w1"))) (vv "dim") h10,
    le_of_holds _ _ _ _ _ _ _ (width_value f c v hv hD) (vv "recTop") h11,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase")
      (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w1"))) (vv "top") h12,
    le_of_holds _ _ _ _ _ _ _ (vv "top") (vv "cb") h13,
    le_of_holds _ _ _ _ _ _ _ (vv "recTop") (vv "dim") h14,
    eq_of_holds _ _ _ _ _ _ _ (vv "offL1") (lit 0) h15⟩
  exact lt_of_holds _ _ _ _ _ _ _ (lit 0)
    (valN_sub _ _ _ _ _ _ _ (vv "w1") hd (Nat.div_le_self _ _)) h2

/-! ## §9 The table law, decoded and re-encoded for the first-loop callee -/

def tailOffset : SExpr :=
  .add (.mul (.var "P") (.var "primeStride")) (.mul (.var "j") (.pow (.lit 2) (.var "w1")))
def tailActual : SExpr := .app "lookupVal" [.var "w1", .var "D", tailOffset, .var "addr"]
def tailIntended : SExpr := .app "lookup1"
  [.var "P", .var "mx", .var "D", .var "w1", .var "P", .var "j", .var "addr"]

theorem tail_table (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (tailFuel F v) c tailReq.requires)
    (tanf : Nat → Nat) (ht : ∀ k, c.lookupArr "Tanf" k = (tanf k : ℂ)) (T : Tables) (hT : T.At c)
    (j addr : Nat) (hj : j < v "W1") (ha : addr < 2 ^ v "w1") :
    AnfFold.anfFoldN tanf (v "w1") (v "D") (v "P" * v "primeStride" + j * 2 ^ v "w1") addr
        (2 ^ v "w1") =
      HoareLoop1Lookup.delta T (v "P") (v "W1") (v "D") (v "w1") (v "P") j addr % 2 ^ v "D" := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := hr
  let cc := (c.withVar "j" (j : ℂ)).withVar "addr" (addr : ℂ)
  have hvars (s : String) (hsj : s ≠ "j") (hsa : s ≠ "addr") :
      cc.lookupVar s = (v s : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hsj, Ne.symm hsa] using hv s
  have vv (f : Nat) (s : String) (hsj : s ≠ "j") (hsa : s ≠ "addr") :=
    valN_var gDefs f cc s (v s) (hvars s hsj hsa)
  have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (addr : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have vo (f : Nat) : SExpr.evalF gDefs f cc tailOffset =
      ((v "P" * v "primeStride" + j * 2 ^ v "w1" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (vv f _ (by decide) (by decide))
      (vv f _ (by decide) (by decide))) (evalF_mul_nat _ _ _ _ _ _ _ (vj f)
        (valN_pow _ _ _ _ _ 2 (v "w1") (evalF_lit_any _ _ _ _) (vv f _ (by decide) (by decide))))
  have hs' := hs j (by
    rw [valN_toN (valN_var _ _ _ _ _ (hv "W1"))]
    exact hj)
  have he := hs' addr (by
    rw [valN_toN (valN_pow gDefs (tailFuel F v) (c.withVar "j" (j : ℂ)) _ _ 2 (v "w1")
      (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (by
        simpa [Ctx.withVar, Ctx.lookupVar] using hv "w1")))]
    exact ha)
  simp only [SProp'.holds, CmpOp.rel] at he
  have hl := AnfFold.lookupVal_value_at tanf (v "w1") (v "D")
    (v "P" * v "primeStride" + j * 2 ^ v "w1") addr (F + v "W1" + 2 + v "w1" + 7) cc ht
    (.var "w1") (.var "D") tailOffset (.var "addr")
    (fun f ↦ vv f _ (by decide) (by decide)) (fun f ↦ vv f _ (by decide) (by decide)) vo va
  have hi := HoareLoop1Lookup.lookup1_app_value
    (F + v "W1" + 2 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2) cc
    (.var "P") (.var "mx") (.var "D") (.var "w1") (.var "P") (.var "j") (.var "addr")
    (v "P") (v "mx") (v "D") (v "w1") (v "P") j addr T hT (v "W1")
    (hvars "W1" (by decide) (by decide))
    (vv _ _ (by decide) (by decide)) (vv _ _ (by decide) (by decide))
    (vv _ _ (by decide) (by decide)) (vv _ _ (by decide) (by decide))
    (vv _ _ (by decide) (by decide)) (vj _) (va _)
  have hlf : F + v "W1" + 2 + v "w1" + 7 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 =
      tailFuel F v := by unfold tailFuel HoareLoop1LookupAgreement.fuel; omega
  have hif : F + v "W1" + 2 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 + v "w1" + 7 =
      tailFuel F v := by unfold tailFuel HoareLoop1LookupAgreement.fuel; omega
  rw [hlf] at hl
  rw [hif] at hi
  change SExpr.evalF gDefs (tailFuel F v) cc tailActual = _ at hl
  change SExpr.evalF gDefs (tailFuel F v) cc tailIntended = _ at hi
  change toI (SExpr.evalF gDefs (tailFuel F v) cc tailActual) =
    toI (SExpr.evalF gDefs (tailFuel F v) cc tailIntended) at he
  rw [hl, hi, toI_natCast, toI_natCast] at he
  exact_mod_cast he

/-- the first-loop callee's context: `tOff ↦ P·primeStride`, the binder `i ↦ P`, and the
tail's own `y`/`x0` rebound to the values the tail's context already carries -/
def calleeValues (v : String → Nat) : String → Nat :=
  fun s ↦ if s = "tOff" then v "P" * v "primeStride" else if s = "i" then v "P" else v s

theorem calleeValues_lookup (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, ((((c.withVar "tOff" ((v "P" * v "primeStride" : Nat) : ℂ)).withVar "i"
      ((v "P" : Nat) : ℂ)).withVar "y" ((v "y" : Nat) : ℂ)).withVar "x0"
        ((v "x0" : Nat) : ℂ)).lookupVar s = (calleeValues v s : ℂ) := by
  intro s
  by_cases hx : s = "x0"
  · subst hx; simp [Ctx.withVar, Ctx.lookupVar, calleeValues]
  by_cases hy : s = "y"
  · subst hy; simp [Ctx.withVar, Ctx.lookupVar, calleeValues]
  by_cases hi : s = "i"
  · subst hi; simp [Ctx.withVar, Ctx.lookupVar, calleeValues]
  by_cases ht : s = "tOff"
  · subst ht; simp [Ctx.withVar, Ctx.lookupVar, calleeValues]
  simpa [Ctx.withVar, Ctx.lookupVar, calleeValues, hx, hy, hi, ht, Ne.symm hx, Ne.symm hy,
    Ne.symm hi, Ne.symm ht] using hv s

theorem calleeValues_ne (v : String → Nat) (s : String) (h1 : s ≠ "tOff") (h2 : s ≠ "i") :
    calleeValues v s = v s := by
  simp [calleeValues, h1, h2]

theorem calleeValues_tOff (v : String → Nat) :
    calleeValues v "tOff" = v "P" * v "primeStride" := rfl

theorem calleeValues_i (v : String → Nat) : calleeValues v "i" = v "P" := rfl

/-- the first loop's `requires` at the callee context, from the layout and the Nat-level table
law alone — so it runs at any base context with these lookups, amplitudes included -/
theorem loop1_requires_of_table (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v) (tanf : Nat → Nat) (T : Tables)
    (hT : T.At c)
    (htab : ∀ j addr, j < v "W1" → addr < 2 ^ v "w1" →
      AnfFold.anfFoldN tanf (v "w1") (v "D") (v "P" * v "primeStride" + j * 2 ^ v "w1")
          addr (2 ^ v "w1") =
        HoareLoop1Lookup.delta T (v "P") (v "W1") (v "D") (v "w1") (v "P") j addr % 2 ^ v "D")
    (ht : ∀ k, c.lookupArr "Tanf" k = (tanf k : ℂ)) :
    SProp'.holds gDefs (tailFuel F v)
      ((((c.withVar "tOff" ((v "P" * v "primeStride" : Nat) : ℂ)).withVar "i"
        ((v "P" : Nat) : ℂ)).withVar "y" ((v "y" : Nat) : ℂ)).withVar "x0" ((v "x0" : Nat) : ℂ))
      gL1Req.requires := by
  set c3 := (((c.withVar "tOff" ((v "P" * v "primeStride" : Nat) : ℂ)).withVar "i"
    ((v "P" : Nat) : ℂ)).withVar "y" ((v "y" : Nat) : ℂ)).withVar "x0" ((v "x0" : Nat) : ℂ) with hc3
  have hv3 := calleeValues_lookup c v hv
  rw [← hc3] at hv3
  have vvs (s : String) := valN_var gDefs (tailFuel F v) c3 s _ (hv3 s)
  have vv (s : String) (h1 : s ≠ "tOff") (h2 : s ≠ "i") :
      SExpr.evalF gDefs (tailFuel F v) c3 (.var s) = (v s : ℂ) :=
    valN_var gDefs _ c3 s (v s) (by rw [hv3 s, calleeValues_ne v s h1 h2])
  have lit (n : Nat) := evalF_lit_any gDefs (tailFuel F v) c3 n
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hL : v "w1" / 2 < 2 ^ (v "w1" / 2) := Nat.lt_two_pow_self
  have hH : v "w1" - v "w1" / 2 < 2 ^ (v "w1" - v "w1" / 2) := Nat.lt_two_pow_self
  have hD := h.adder_width
  have hstride : SExpr.evalF gDefs (tailFuel F v) c3 HoareLoop1Contract.strideExpr
      = (recordStride v : ℂ) :=
    valN_sub _ _ _ _ _ _ 2 (evalF_add_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 (v "w1") (lit 2) (vv "w1" (by decide) (by
          decide)))
        (vv "w1" (by decide) (by decide)) (by omega))
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "D" (by decide) (by decide)))) (lit 2) (by omega)
  have hwidth : v "W1" * recordStride v ≤ tailWidth v := by unfold tailWidth; omega
  unfold ResourceProof.gL1Req
  simp only [SProp'.holds]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact holds_lt _ _ _ _ _ _ _ (lit 0) (vv "w1" (by decide) (by decide))
      (by have := h.half_pos; omega)
  · exact holds_le _ _ _ _ _ _ _ (lit 2) (vv "D" (by decide) (by decide)) hD
  · exact holds_le _ _ _ _ _ _ _ (vv "m" (by decide) (by decide))
      (evalF_mul_nat _ _ _ _ _ _ _ (vv "W1"
      (by decide) (by decide)) (vv "w1" (by decide) (by decide))) h.covers
  · exact holds_lt _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (vv "W1" (by decide) (by decide)) (vv "w1"
      (by decide) (by decide)))
      (evalF_add_nat _ _ _ _ _ _ _ (vv "m" (by decide) (by decide))
        (vv "w1" (by decide) (by decide))) h.last_window
  · exact holds_eq _ _ _ _ _ _ _ (vvs "tOff") (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (vvs "i") (vv "primeStride" (by decide) (by decide)))
      (vv "offL1" (by
          decide) (by decide)))
      (by rw [calleeValues_tOff, calleeValues_i]; have := h.off_zero; omega)
  · exact holds_le _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv "expBase" (by decide) (by decide)) (vv
      "m" (by decide) (by decide))) (vv "dlogBase" (by decide) (by decide))
      h.exp_dlog
  · exact holds_le _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase" (by decide) (by decide))
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (vv "D" (by decide) (by decide))))
      (vv "addrBase" (by decide) (by decide)) h.dlog_addr
  · exact holds_le _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase" (by decide) (by decide)) (vv
      "w1" (by decide) (by decide))) (vv "ppBase" (by decide) (by decide))
      h.addr_pp
  · exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase" (by decide) (by decide))
      (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w1" (by decide) (by decide)))) (vv "dim" (by decide) (by
          decide)) h.pp_dim
  · exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "cb" (by decide) (by decide))
      (evalF_mul_nat _ _ _ _ _ _ _ (vv "W1" (by decide) (by decide)) hstride))
      (vv "dim" (by decide) (by
          decide))
      (by have := h.records_fit; have := h.rec_dim; omega)
  · exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase" (by decide) (by decide))
      (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "w1" (by decide) (by decide)))) (vv "cb" (by decide) (by
          decide))
      (by have := h.pp_top; have := h.top_cb; omega)
  · -- the table law at `i = P`, `tOff = P · primeStride`
    intro j hj addr ha
    rw [valN_toN (vv "W1" (by decide) (by decide))] at hj
    rw [valN_toN (valN_pow gDefs (tailFuel F v) (c3.withVar "j" (j : ℂ)) _ _ 2 (v "w1")
      (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (by
        simpa [Ctx.withVar, Ctx.lookupVar] using! hv3 "w1")))] at ha
    let cc := (c3.withVar "j" (j : ℂ)).withVar "addr" (addr : ℂ)
    have hvars (s : String) (hsj : s ≠ "j") (hsa : s ≠ "addr") :
        cc.lookupVar s = (calleeValues v s : ℂ) := by
      simpa [cc, Ctx.withVar, Ctx.lookupVar, Ne.symm hsj, Ne.symm hsa] using hv3 s
    have vvc (f : Nat) (s : String) (hsj : s ≠ "j") (hsa : s ≠ "addr") (h1 : s ≠ "tOff")
        (h2 : s ≠ "i") : SExpr.evalF gDefs f cc (.var s) = (v s : ℂ) :=
      valN_var gDefs f cc s (v s) (by rw [hvars s hsj hsa, calleeValues_ne v s h1 h2])
    have vt (f : Nat) : SExpr.evalF gDefs f cc (.var "tOff") = ((v "P" * v "primeStride" : Nat) :
        ℂ) :=
      valN_var gDefs f cc _ _ (by rw [hvars _ (by decide) (by decide), calleeValues_tOff])
    have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (v "P" : ℂ) :=
      valN_var gDefs f cc _ _ (by rw [hvars _ (by decide) (by decide), calleeValues_i])
    have vj (f : Nat) : SExpr.evalF gDefs f cc (.var "j") = (j : ℂ) := by
      simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have va (f : Nat) : SExpr.evalF gDefs f cc (.var "addr") = (addr : ℂ) := by
      simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vo (f : Nat) : SExpr.evalF gDefs f cc HoareLoop1LookupAgreement.offset =
        ((v "P" * v "primeStride" + j * 2 ^ v "w1" : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (vt f)
        (evalF_mul_nat _ _ _ _ _ _ _ (vj f)
          (valN_pow _ _ _ _ _ 2 (v "w1") (evalF_lit_any _ _ _ _)
            (vvc f "w1" (by decide) (by decide) (by decide) (by decide))))
    have hl := AnfFold.lookupVal_value_at tanf (v "w1") (v "D")
      (v "P" * v "primeStride" + j * 2 ^ v "w1") addr (F + v "W1" + 2 + v "w1" + 7) cc ht
      (.var "w1") (.var "D") HoareLoop1LookupAgreement.offset (.var "addr")
      (fun f ↦ vvc f _ (by decide) (by decide) (by decide) (by decide))
      (fun f ↦ vvc f _ (by decide) (by decide) (by decide) (by decide)) vo va
    have hi := HoareLoop1Lookup.lookup1_app_value
      (F + v "W1" + 2 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2) cc
      (.var "P") (.var "mx") (.var "D") (.var "w1") (.var "i") (.var "j") (.var "addr")
      (v "P") (v "mx") (v "D") (v "w1") (v "P") j addr T hT (v "W1")
      (by rw [hvars "W1" (by decide) (by decide), calleeValues_ne v "W1" (by decide) (by decide)])
      (vvc _ _ (by decide) (by decide) (by decide) (by decide))
      (vvc _ _ (by decide) (by decide) (by decide) (by decide))
      (vvc _ _ (by decide) (by decide) (by decide) (by decide))
      (vvc _ _ (by decide) (by decide) (by decide) (by decide)) (vi _) (vj _) (va _)
    have hlf : F + v "W1" + 2 + v "w1" + 7 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 =
        tailFuel F v := by unfold tailFuel HoareLoop1LookupAgreement.fuel; omega
    have hif : F + v "W1" + 2 + AnfFold.anfFuel (v "w1") (v "D") (2 ^ v "w1") + 2 + v "w1" + 7 =
        tailFuel F v := by unfold tailFuel HoareLoop1LookupAgreement.fuel; omega
    rw [hlf] at hl
    rw [hif] at hi
    exact holds_eq gDefs (tailFuel F v) cc HoareLoop1LookupAgreement.actual
      HoareLoop1LookupAgreement.intended _ _ hl hi (htab j addr hj ha)

/-- the first-loop row's `requires` at the callee context, from the tail's own `requires`. -/
theorem loop1_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v)
    (hr : SProp'.holds gDefs (tailFuel F v) c tailReq.requires)
    (tanf : Nat → Nat) (ht : ∀ k, c.lookupArr "Tanf" k = (tanf k : ℂ)) (T : Tables)
    (hT : T.At c) :
    SProp'.holds gDefs (tailFuel F v)
      ((((c.withVar "tOff" ((v "P" * v "primeStride" : Nat) : ℂ)).withVar "i"
        ((v "P" : Nat) : ℂ)).withVar "y" ((v "y" : Nat) : ℂ)).withVar "x0" ((v "x0" : Nat) : ℂ))
      gL1Req.requires :=
  loop1_requires_of_table F c v hv h tanf T hT
    (fun j addr hj ha ↦ tail_table F c v hv hr tanf ht T hT j addr hj ha) ht


/-! ## §10 The first-loop row, consumed as a cells triple with the tail's record bands riding -/

/-- a parsed `BlockAt` between two basis writers is a cells triple -/
theorem triple_of_blockAt {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {C : BaseCom dim} {wp wq : Writer}
    (hA : b.assumes = some { ket := .w wp }) (hE : b.ensures = some { ket := .w wq })
    (hwp : isBasisWriter wp = true) (hwq : isBasisWriter wq = true)
    (h : BlockAt b de fuel c dim C) :
    Triple (satCells dim (writerCells de fuel c wp)) C (satCells dim (writerCells de fuel c
        wq)) := by
  intro ρ hρ
  have hin : AssertionHolds de fuel c dim b.assumes ρ := by
    simpa only [AssertionHolds, postHolds, hA, Assertion.asWriter] using
      (satisfiesWriter_iff_satCells de fuel c dim wp hwp ρ).mpr hρ
  have hout := h ρ hin
  exact (satisfiesWriter_iff_satCells de fuel c dim wq hwq _).mp
    (by simpa only [AssertionHolds, postHolds, hE, Assertion.asWriter] using hout)

/-- the first-loop row's `assumes`, as a cell list (the writer's own tensor order) -/
def loopInList (v : String → Nat) : List (Nat × Bool) :=
  (((((zeroBandCells (v "addrBase") (v "w1") ++ HoareLoop1Frame.products v) ++
    wordCells (v "expBase") 1 (v "m") (v "y")) ++
    wordCells (v "dlogBase" + 1) 3 (v "D") (v "x0")) ++
    wordCells (v "dlogBase" + 0) 3 (v "D") 0) ++
    wordCells (v "dlogBase" + 2) 3 (v "D") 0) ++ HoareLoop1Frame.futureRecords v 0

/-- the first-loop row's `ensures`, as a cell list -/
def loopOutList (v : String → Nat) (sum : Nat) : List (Nat × Bool) :=
  (((wordCells (v "expBase") 1 (v "m") (v "y") ++ wordCells (v "dlogBase" + 1) 3 (v "D") sum) ++
    wordCells (v "dlogBase" + 0) 3 (v "D") 0) ++ zeroBandCells (v "addrBase") (v "w1")) ++
    HoareLoop1Frame.products v

theorem loopIn_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ loopInList v, p.1 < v "dim" := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have := h.exp_dlog; have := h.dlog_addr; have := h.addr_pp; have := h.pp_dim
  have := h.records_fit; have := h.rec_dim; have := h.pp_top; have := h.top_cb
  have hwidth : v "W1" * recordStride v ≤ tailWidth v := by unfold tailWidth; omega
  intro p hp
  simp only [loopInList, List.mem_append, mem_zeroBandCells,
    FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
    HoareLoop1Frame.products, HoareLoop1Frame.futureRecords, HoareLoop1Frame.recordStart,
    Nat.sub_zero, Nat.zero_mul, Nat.add_zero] at hp
  rcases hp with ((((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
    | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;> dsimp only <;> omega

theorem loopOut_fit (v : String → Nat) (h : Layout v) (sum : Nat) :
    ∀ p ∈ loopOutList v sum, p.1 < v "dim" := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have := h.exp_dlog; have := h.dlog_addr; have := h.addr_pp; have := h.pp_dim
  intro p hp
  simp only [loopOutList, List.mem_append, mem_zeroBandCells,
    FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
    HoareLoop1Frame.products] at hp
  rcases hp with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk,
      rfl⟩) <;>
    dsimp only <;> omega


/-! ## §11 Cell bookkeeping -/

theorem satCells_append_iff {dim : Nat} (A B : List (Nat × Bool))
    (hA : ∀ p ∈ A, p.1 < dim) (hB : ∀ p ∈ B, p.1 < dim) (ρ : DensityMat dim) :
    satCells dim (A ++ B) ρ ↔ satCells dim A ρ ∧ satCells dim B ρ := by
  have hAB : ∀ p ∈ A ++ B, p.1 < dim := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hA p hp
    · exact hB p hp
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ satCells_append h.1 h.2⟩
  · exact satCells_of_sub dim (A ++ B) A hAB (fun p hp ↦ List.mem_append_left _ hp) ρ h
  · exact satCells_of_sub dim (A ++ B) B hAB (fun p hp ↦ List.mem_append_right _ hp) ρ h

/-- frame an untouched cell list beside a cells triple -/
theorem triple_frame {dim : Nat} {C : BaseCom dim} {L M R : List (Nat × Bool)}
    (h : Triple (satCells dim L) C (satCells dim M)) (hR : ∀ p ∈ R, ComAvoids p.1 C) :
    Triple (fun ρ ↦ satCells dim L ρ ∧ satCells dim R ρ) C
      (fun ρ ↦ satCells dim M ρ ∧ satCells dim R ρ) :=
  fun ρ hρ ↦ ⟨h ρ hρ.1, satCells_frame_of_avoids R hR ρ hρ.2⟩

/-- a cells triple between list assertions, from one between their conjunctive splits -/
theorem triple_lists {dim : Nat} {C : BaseCom dim} {L M R L' M' : List (Nat × Bool)}
    (hLd : ∀ p ∈ L, p.1 < dim) (hRd : ∀ p ∈ R, p.1 < dim) (hMd : ∀ p ∈ M, p.1 < dim)
    (hL : ∀ p ∈ L ++ R, p ∈ L') (hLd' : ∀ p ∈ L', p.1 < dim)
    (hM : ∀ p ∈ M', p ∈ M ++ R)
    (h : Triple (satCells dim L) C (satCells dim M)) (hR : ∀ p ∈ R, ComAvoids p.1 C) :
    Triple (satCells dim L') C (satCells dim M') := by
  intro ρ hρ
  have h1 := satCells_of_sub dim L' (L ++ R) hLd' hL ρ hρ
  have h2 := (satCells_append_iff L R hLd hRd ρ).mp h1
  have h3 := triple_frame h hR ρ h2
  have h4 := (satCells_append_iff M R hMd hRd _).mpr h3
  exact satCells_of_sub dim (M ++ R) M' (fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · exact hMd p hp
    · exact hRd p hp) hM _ h4

def kL (v : String → Nat) : Nat := v "w1" / 2
def kH (v : String → Nat) : Nat := v "w1" - v "w1" / 2

theorem halves_le (v : String → Nat) (h : Layout v) :
    2 ^ kL v + 2 ^ kH v ≤ 2 ^ v "w1" := by
  have h1 := h.half_pos
  have h2 := h.half_pos'
  have hsum : kL v + kH v = v "w1" := by unfold kL kH; omega
  have ha : 2 ≤ 2 ^ kL v := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ kL v := Nat.pow_le_pow_right (by omega) h1
  have hb : 2 ≤ 2 ^ kH v := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ kH v := Nat.pow_le_pow_right (by omega) h2
  rw [← hsum, pow_add]
  exact Nat.add_le_mul ha hb

theorem relStride_eq (v : String → Nat) (h : Layout v) :
    relStride v = (2 ^ kL v - kL v - 1) + (2 ^ kH v - kH v - 1) :=
  relStride_split v h.half_pos h.half_pos'

/-! the window's cell pieces -/

def expC (v : String → Nat) (y : Nat) : List (Nat × Bool) := wordCells (v "expBase") 1 (v "m") y
def rail1C (v : String → Nat) : List (Nat × Bool) := wordCells (v "dlogBase" + 1) 3 (v "D") 0
def addrC (v : String → Nat) (a : Nat) : List (Nat × Bool) := wordCells (v "addrBase") 1 (v "w1") a
def addrLoC (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (kL v)).map (fun i ↦ (v "addrBase" + i, (a % 2 ^ kL v).testBit i))
def addrHiC (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (kH v)).map (fun i ↦ (v "addrBase" + kL v + i, (a / 2 ^ kL v).testBit i))
def ppLowZ (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "ppBase") (2 ^ kL v)
def ppHighZ (v : String → Nat) : List (Nat × Bool) := zeroBandCells (v "ppBase" + 2 ^ kL v) (2 ^ kH
    v)
def ppRestZ (v : String → Nat) : List (Nat × Bool) :=
  zeroBandCells (v "ppBase" + 2 ^ kL v + 2 ^ kH v) (2 ^ v "w1" - 2 ^ kL v - 2 ^ kH v)
def ppLowP (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (2 ^ kL v)).map (fun S ↦ (v "ppBase" + S,
    FormalRV.Audit.SharedGadgets.SemanticProof.ppUpto (a % 2 ^ kL v) S (kL v)))
def ppHighP (v : String → Nat) (a : Nat) : List (Nat × Bool) :=
  (List.range (2 ^ kH v)).map (fun S ↦ (v "ppBase" + 2 ^ kL v + S,
    FormalRV.Audit.SharedGadgets.SemanticProof.ppUpto (a / 2 ^ kL v) S (kH v)))
def relC (v : String → Nat) (j : Nat) : List (Nat × Bool) :=
  zeroBandCells (relBase v j) ((v "W1" - j) * relStride v)
def wL (v : String → Nat) : Nat := 2 ^ kL v - kL v - 1
def wH (v : String → Nat) : Nat := 2 ^ kH v - kH v - 1
def relC' (v : String → Nat) (j : Nat) : List (Nat × Bool) :=
  zeroBandCells (relBase v j + wL v) ((v "W1" - j) * relStride v - wL v)

/-- the loop invariant of the window loop: exponent, cleared dlog rail, clean address and
power-product bands, and every not-yet-consumed release record clean -/
def tailState (v : String → Nat) (y j : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrC v 0 ++ zeroBandCells (v "ppBase") (2 ^ v "w1") ++ relC v j


/-! ## §12 The window pieces: membership, fit, splits -/

theorem mem_map_range {n : Nat} {g : Nat → Nat × Bool} {p : Nat × Bool} :
    p ∈ (List.range n).map g ↔ ∃ k, k < n ∧ p = g k := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

theorem addrC_split (v : String → Nat) (h : Layout v) (a : Nat) (p : Nat × Bool) :
    p ∈ addrC v a ↔ p ∈ addrLoC v a ∨ p ∈ addrHiC v a := by
  have hsum : kL v + kH v = v "w1" := by unfold kL kH; omega
  simp only [addrC, addrLoC, addrHiC, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells,
    mem_map_range, Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hlt : i < kL v
    · exact Or.inl ⟨i, hlt, by simp [Nat.testBit_mod_two_pow, hlt]⟩
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hlt)
      refine Or.inr ⟨i', by omega, ?_⟩
      rw [Nat.testBit_div_two_pow, Nat.add_comm i' (kL v), Nat.add_assoc]
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, by simp [Nat.testBit_mod_two_pow, hi]⟩
    · refine ⟨kL v + i, by omega, ?_⟩
      rw [Nat.testBit_div_two_pow, Nat.add_comm i (kL v), Nat.add_assoc]

theorem pp_split (v : String → Nat) (h : Layout v) (p : Nat × Bool) :
    p ∈ zeroBandCells (v "ppBase") (2 ^ v "w1") ↔
      p ∈ ppLowZ v ∨ p ∈ ppHighZ v ∨ p ∈ ppRestZ v := by
  have hh := halves_le v h
  have hpL : 0 < 2 ^ kL v := Nat.two_pow_pos _
  have hpH : 0 < 2 ^ kH v := Nat.two_pow_pos _
  simp only [ppLowZ, ppHighZ, ppRestZ, mem_zeroBandCells]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h1 : k < 2 ^ kL v
    · exact Or.inl ⟨k, h1, rfl⟩
    by_cases h2 : k < 2 ^ kL v + 2 ^ kH v
    · exact Or.inr (Or.inl ⟨k - 2 ^ kL v, by omega, by congr 1; omega⟩)
    · exact Or.inr (Or.inr ⟨k - 2 ^ kL v - 2 ^ kH v, by omega, by congr 1; omega⟩)
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨2 ^ kL v + k, by omega, by congr 1; omega⟩
    · exact ⟨2 ^ kL v + 2 ^ kH v + k, by omega, by congr 1; omega⟩

theorem rel_split (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") (p : Nat × Bool) :
    p ∈ relC v j ↔ p ∈ zeroBandCells (relBase v j) (wL v) ∨ p ∈ relC' v j := by
  have hrs := relStride_eq v h
  have htrip : relStride v ≤ (v "W1" - j) * relStride v := by
    calc relStride v = 1 * relStride v := (Nat.one_mul _).symm
      _ ≤ (v "W1" - j) * relStride v := Nat.mul_le_mul_right _ (by omega)
  have hL : kL v < 2 ^ kL v := Nat.lt_two_pow_self
  have hH : kH v < 2 ^ kH v := Nat.lt_two_pow_self
  have hwl : wL v + wH v = relStride v := by unfold wL wH; omega
  simp only [relC, relC', mem_zeroBandCells]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h1 : k < wL v
    · exact Or.inl ⟨k, h1, rfl⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h1)
      exact Or.inr ⟨k', by omega, by rw [Nat.add_assoc]⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨wL v + k, by omega, by rw [Nat.add_assoc]⟩

theorem rel_split' (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1")
    (p : Nat × Bool) :
    p ∈ relC' v j ↔ p ∈ zeroBandCells (relBase v j + wL v) (wH v) ∨ p ∈ relC v (j + 1) := by
  have hrs := relStride_eq v h
  have hsucc : (v "W1" - j) * relStride v = relStride v + (v "W1" - (j + 1)) * relStride v := by
    rw [show v "W1" - j = (v "W1" - (j + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hL : kL v < 2 ^ kL v := Nat.lt_two_pow_self
  have hH : kH v < 2 ^ kH v := Nat.lt_two_pow_self
  have hwl : wL v + wH v = relStride v := by unfold wL wH; omega
  have hnext : relBase v (j + 1) = relBase v j + wL v + wH v := by
    unfold relBase; rw [← hwl]; ring
  simp only [relC, relC', mem_zeroBandCells, hnext]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases h1 : k < wH v
    · exact Or.inl ⟨k, h1, rfl⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h1)
      exact Or.inr ⟨k', by omega, by simp only [Nat.add_assoc]⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨wH v + k, by omega, by simp only [Nat.add_assoc]⟩

/-- every window piece sits inside the register -/
theorem window_geometry (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    v "expBase" + v "m" ≤ v "dlogBase" ∧ v "dlogBase" + 3 * v "D" ≤ v "addrBase" ∧
    v "addrBase" + v "w1" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "w1" ≤ v "cb" ∧
    kL v + kH v = v "w1" ∧ 2 ^ kL v + 2 ^ kH v ≤ 2 ^ v "w1" ∧ 1 ≤ kL v ∧ 1 ≤ kH v ∧
    kL v + 1 ≤ 2 ^ kL v ∧ kH v + 1 ≤ 2 ^ kH v ∧
    v "cb" ≤ mzBase v ∧ mzBase v + v "D" ≤ relBase v 0 ∧ relBase v 0 ≤ relBase v j ∧
    relBase v j + relStride v ≤ relBase v (j + 1) ∧
    relBase v j + (v "W1" - j) * relStride v ≤ v "cb" + tailWidth v ∧
    v "cb" + tailWidth v ≤ v "dim" ∧ relStride v = wL v + wH v := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hL : kL v < 2 ^ kL v := Nat.lt_two_pow_self
  have hH : kH v < 2 ^ kH v := Nat.lt_two_pow_self
  have hrs := relStride_eq v h
  have h1 := h.half_pos
  have h2 := h.half_pos'
  have hsum : kL v + kH v = v "w1" := by unfold kL kH; omega
  have hhalves := halves_le v h
  have hmul : (v "W1" - j) * relStride v + j * relStride v = v "W1" * relStride v := by
    rw [← Nat.add_mul]; congr 1; omega
  have hjr : (j + 1) * relStride v ≤ v "W1" * relStride v := Nat.mul_le_mul_right _ hj
  refine ⟨h.exp_dlog, h.dlog_addr, h.addr_pp, by have := h.pp_top; have := h.top_cb; omega,
    hsum, hhalves, h1, h2, by unfold kL at *; omega, by unfold kH at *; omega,
    Nat.le_add_right _ _, ?_, ?_, ?_, ?_, by have := h.records_fit; have := h.rec_dim; omega,
    by unfold wL wH; exact hrs⟩
  · unfold relBase; omega
  · unfold relBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.zero_le _)) _
  · unfold relBase; rw [Nat.add_mul, Nat.one_mul]; omega
  · unfold relBase mzBase tailWidth; rw [Nat.add_mul, Nat.one_mul] at hjr; omega

/-! fit lemmas for the pieces -/

theorem expC_fit (v : String → Nat) (h : Layout v) (y : Nat) : ∀ p ∈ expC v y, p.1 < v "dim" := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have := h.exp_dlog; have := h.dlog_addr; have := h.addr_pp; have := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp
    hp
  dsimp only; omega

theorem rail1C_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ rail1C v, p.1 < v "dim" := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have := h.dlog_addr; have := h.addr_pp; have := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp
    hp
  dsimp only; omega

theorem addrC_fit (v : String → Nat) (h : Layout v) (a : Nat) : ∀ p ∈ addrC v a, p.1 < v "dim" := by
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have := h.addr_pp; have := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp
    hp
  dsimp only; omega

theorem addrLo_fit (v : String → Nat) (h : Layout v) (a : Nat) :
    ∀ p ∈ addrLoC v a, p.1 < v "dim" := by
  intro p hp
  have := addrC_fit v h a p ((addrC_split v h a p).mpr (Or.inl hp))
  exact this

theorem addrHi_fit (v : String → Nat) (h : Layout v) (a : Nat) :
    ∀ p ∈ addrHiC v a, p.1 < v "dim" := by
  intro p hp
  exact addrC_fit v h a p ((addrC_split v h a p).mpr (Or.inr hp))

theorem ppBand_fit (v : String → Nat) (h : Layout v) :
    ∀ p ∈ zeroBandCells (v "ppBase") (2 ^ v "w1"), p.1 < v "dim" := by
  have := h.pp_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  dsimp only; omega

theorem ppLowZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ ppLowZ v, p.1 < v "dim" :=
  fun p hp ↦ ppBand_fit v h p ((pp_split v h p).mpr (Or.inl hp))
theorem ppHighZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ ppHighZ v, p.1 < v "dim" :=
  fun p hp ↦ ppBand_fit v h p ((pp_split v h p).mpr (Or.inr (Or.inl hp)))
theorem ppRestZ_fit (v : String → Nat) (h : Layout v) : ∀ p ∈ ppRestZ v, p.1 < v "dim" :=
  fun p hp ↦ ppBand_fit v h p ((pp_split v h p).mpr (Or.inr (Or.inr hp)))

theorem ppLowP_fit (v : String → Nat) (h : Layout v) (a : Nat) : ∀ p ∈ ppLowP v a, p.1 < v
    "dim" := by
  have := h.pp_dim; have := halves_le v h
  have hpL : 0 < 2 ^ kL v := Nat.two_pow_pos _
  have hpH : 0 < 2 ^ kH v := Nat.two_pow_pos _
  intro p hp
  obtain ⟨k, hk, rfl⟩ := mem_map_range.mp hp
  dsimp only; omega

theorem ppHighP_fit (v : String → Nat) (h : Layout v) (a : Nat) :
    ∀ p ∈ ppHighP v a, p.1 < v "dim" := by
  have := h.pp_dim; have := halves_le v h
  have hpL : 0 < 2 ^ kL v := Nat.two_pow_pos _
  have hpH : 0 < 2 ^ kH v := Nat.two_pow_pos _
  intro p hp
  obtain ⟨k, hk, rfl⟩ := mem_map_range.mp hp
  dsimp only; omega

theorem relC_fit (v : String → Nat) (h : Layout v) (j : Nat) (hj : j ≤ v "W1") :
    ∀ p ∈ relC v j, p.1 < v "dim" := by
  have hjr : (v "W1" - j) * relStride v + j * relStride v = v "W1" * relStride v := by
    rw [← Nat.add_mul]; congr 1; omega
  have := h.records_fit; have := h.rec_dim
  intro p hp
  obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  dsimp only; simp only [relBase, mzBase, tailWidth] at *; omega

theorem relC'_fit (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    ∀ p ∈ relC' v j, p.1 < v "dim" :=
  fun p hp ↦ relC_fit v h j hj.le p ((rel_split v h j hj p).mpr (Or.inr hp))

theorem relZ_fit (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    ∀ p ∈ zeroBandCells (relBase v j) (wL v), p.1 < v "dim" :=
  fun p hp ↦ relC_fit v h j hj.le p ((rel_split v h j hj p).mpr (Or.inl hp))

theorem relZ'_fit (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    ∀ p ∈ zeroBandCells (relBase v j + wL v) (wH v), p.1 < v "dim" :=
  fun p hp ↦ relC'_fit v h j hj p ((rel_split' v h j hj p).mpr (Or.inl hp))


/-! ## §13 The window's seven statements, as cells triples -/


/-! avoidance of each window command by the wires it does not touch -/

theorem copy_avoids (v : String → Nat) (h : Layout v) (j : Nat) (q : Nat)
    (hq : (v "dlogBase" ≤ q ∧ q < v "addrBase") ∨ v "ppBase" ≤ q) :
    ComAvoids q (HoareLoop1Lowering.copyCommand v j) := by
  have := h.exp_dlog; have := h.addr_pp; have := h.dlog_addr
  have hw1 : HoareLoop1CopyContract.width v j ≤ v "w1" := Nat.min_le_left _ _
  have hw2 : HoareLoop1CopyContract.width v j ≤ v "m" - j * v "w1" := Nat.min_le_right _ _
  unfold HoareLoop1Lowering.copyCommand
  apply HoareCascadeContract.command_avoids
  · intro i hi
    simp only [HoareLoop1CopyContract.values] at hi ⊢
    omega
  · intro i hi
    simp only [HoareLoop1CopyContract.values] at hi ⊢
    omega

/-- the geometry the avoidance lemmas need: the address, product and release bands in order -/
theorem avoid_geometry (v : String → Nat) (h : Layout v) (j : Nat) :
    v "addrBase" + v "w1" ≤ v "ppBase" ∧ kL v + kH v = v "w1" ∧
    2 ^ kL v + 2 ^ kH v ≤ 2 ^ v "w1" ∧ kL v < 2 ^ kL v ∧ kH v < 2 ^ kH v ∧
    v "ppBase" + 2 ^ v "w1" ≤ relBase v j := by
  have hsum : kL v + kH v = v "w1" := by unfold kL kH; omega
  refine ⟨h.addr_pp, hsum, halves_le v h, Nat.lt_two_pow_self, Nat.lt_two_pow_self, ?_⟩
  have := h.pp_top; have := h.top_cb
  unfold relBase mzBase
  omega

theorem ppLow_avoids (v : String → Nat) (h : Layout v) (q : Nat)
    (hq : q < v "addrBase" ∨ (v "addrBase" + kL v ≤ q ∧ q < v "ppBase") ∨
      v "ppBase" + 2 ^ kL v ≤ q) :
    ComAvoids q (ppLow v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := avoid_geometry v h 0
  exact FormalRV.Audit.SharedGadgets.HoarePowerProductSupport.command_avoids (v "dim") (kL v)
    (v "addrBase") (v "ppBase") q h.half_pos (fun i hi ↦ by omega) (fun s hs ↦ by omega)

theorem ppHigh_avoids (v : String → Nat) (h : Layout v) (q : Nat)
    (hq : q < v "addrBase" + kL v ∨ (v "addrBase" + v "w1" ≤ q ∧ q < v "ppBase" + 2 ^ kL v) ∨
      v "ppBase" + 2 ^ kL v + 2 ^ kH v ≤ q) :
    ComAvoids q (ppHigh v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := avoid_geometry v h 0
  exact FormalRV.Audit.SharedGadgets.HoarePowerProductSupport.command_avoids (v "dim") (kH v)
    (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v) q h.half_pos' (fun i hi ↦ by omega)
    (fun s hs ↦ by omega)

theorem relLow_avoids (v : String → Nat) (h : Layout v) (j : Nat) (q : Nat)
    (hq : q < v "addrBase" ∨ (v "addrBase" + kL v ≤ q ∧ q < v "ppBase") ∨
      (v "ppBase" + 2 ^ kL v ≤ q ∧ q < relBase v j) ∨ relBase v j + wL v ≤ q) :
    ComAvoids q (relLow v j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := avoid_geometry v h j
  exact FormalRV.Audit.SharedGadgets.HoarePowerProductSupport.release_avoids (v "dim") q (kL v)
    (v "addrBase") (v "ppBase") (relBase v j) PPRelease.lamCZ (fun i hi ↦ by omega)
    (fun i hi ↦ by omega) (fun i hi ↦ by unfold wL at hq; omega)

theorem relHigh_avoids (v : String → Nat) (h : Layout v) (j : Nat) (q : Nat)
    (hq : q < v "addrBase" + kL v ∨ (v "addrBase" + v "w1" ≤ q ∧ q < v "ppBase" + 2 ^ kL v) ∨
      (v "ppBase" + 2 ^ kL v + 2 ^ kH v ≤ q ∧ q < relBase v j + wL v) ∨
      relBase v j + wL v + wH v ≤ q) :
    ComAvoids q (relHigh v j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := avoid_geometry v h j
  have hcb : relBase v j + 2 ^ (v "w1" / 2) - v "w1" / 2 - 1 = relBase v j + wL v := by
    unfold wL kL at *; omega
  unfold relHigh
  rw [hcb]
  exact FormalRV.Audit.SharedGadgets.HoarePowerProductSupport.release_avoids (v "dim") q (kH v)
    (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v) (relBase v j + wL v) PPRelease.lamCZ
    (fun i hi ↦ by omega) (fun i hi ↦ by omega) (fun i hi ↦ by unfold wH at hq; omega)


/-! ## §14 The copy row at the tail context, the readout step, and one window -/

/-- the window copy and uncopy are the first-loop copy row (`cxCascade`'s parsed block) read
at the callee context that the tail's `requires` supplies; the valuation differs from the
tail's only on `tOff`/`i`, which neither the copy command nor its registers mention. -/
theorem copy_core (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (h : Layout v)
    (hr : SProp'.holds gDefs (tailFuel F v) c tailReq.requires)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
    (T : Tables) (hT : T.At c)
    (j : Nat) (hj : j < v "W1") (y : Nat) (hy : y < 2 ^ v "m") :
    Triple (satCells (v "dim") (expC v y ++ addrC v 0)) (HoareLoop1Lowering.copyCommand v j)
        (satCells (v "dim") (expC v y ++ addrC v (window v j y))) ∧
      Triple (satCells (v "dim") (expC v y ++ addrC v (window v j y)))
        (HoareLoop1Lowering.copyCommand v j) (satCells (v "dim") (expC v y ++ addrC v 0)) := by
  have hv3 := calleeValues_lookup c v hv
  have hr3 := loop1_requires F c v hv h hr _ ht T hT
  obtain ⟨C, hc, _, rows⟩ := HoareLoop1CopyCells.parsed_registers (tailFuel F v) G _
    (calleeValues v) hv3 hr3 j hj aenv
  have he := Option.some.inj (hc.symm.trans
    (HoareLoop1Lowering.copy_lower G (calleeValues v) j aenv))
  subst he
  exact rows y hy

/-- the readout row's valuation: rail 1 of the dlog band, recorded into the band after the
first loop's records -/
def mzVal (v : String → Nat) : String → Nat
  | "base" => v "dlogBase" + 1
  | "stride" => 3
  | "cb" => mzBase v
  | "W" => v "D"
  | s => v s

theorem mz_geometry (v : String → Nat) (h : Layout v) :
    HoareReadoutContracts.Geometry (mzVal v) := by
  have := h.exp_dlog; have := h.dlog_addr; have := h.addr_pp; have := h.pp_dim
  have := h.pp_top; have := h.top_cb; have := h.records_fit; have := h.rec_dim
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hmz : v "cb" ≤ mzBase v := Nat.le_add_right _ _
  have hwidth : v "W1" * recordStride v + v "D" ≤ tailWidth v := by unfold tailWidth; omega
  refine ⟨show 0 < 3 by decide, ?_, ?_, ?_⟩
  · intro k hk
    show v "dlogBase" + 1 + 3 * k < v "dim"
    change k < v "D" at hk
    omega
  · show mzBase v + v "D" ≤ v "dim"
    unfold mzBase at *
    omega
  · intro i j hi hj
    show v "dlogBase" + 1 + 3 * i ≠ mzBase v + j
    change i < v "D" at hi
    change j < v "D" at hj
    unfold mzBase at *
    omega

/-- the readout row at the tail's context: the parsed spectator-framed `mzDescending` row
(`HoareMzFramedRow.chain_lists`), with the rest of the state carried by the row's spectator
family. -/
theorem mz_step (v : String → Nat) (h : Layout v) (x : Nat) :
    Triple (satCells (v "dim") (loopOutList v x ++ (zeroBandCells (mzBase v) (v "D") ++ relC v 0)))
      (MzOutcomes.mzChain (v "dim") (v "dlogBase" + 1) 3 (mzBase v) (v "D"))
      (satCells (v "dim") (tailState v (v "y") 0)) := by
  have hg := mz_geometry v h
  obtain ⟨g1, g2, g3, g4, -, -, -, -, -, -, g11, g12, -, -, g15, g16, -⟩ :=
    window_geometry v h 0 h.windows_pos
  have hw1 : v "w1" < 2 ^ v "w1" := Nat.lt_two_pow_self
  have hmz : mzBase v + v "D" ≤ v "dim" := by
    have := Nat.zero_le ((v "W1" - 0) * relStride v)
    omega
  have hac : ∀ p, p ∈ addrC v 0 ↔ p ∈ zeroBandCells (v "addrBase") (v "w1") := by
    intro p
    simp only [addrC, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells, Nat.one_mul, Nat.zero_testBit]
  refine HoareMzFramedRow.chain_lists (mzVal v) hg x (expC v (v "y") ++
    wordCells (v "dlogBase" + 0) 3 (v "D") 0 ++ zeroBandCells (v "addrBase") (v "w1") ++
    HoareLoop1Frame.products v ++ relC v 0) _ _ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    show p.1 < v "dim"
    simp only [List.mem_append] at hp
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · exact expC_fit v h _ p hp
    · obtain ⟨k, hk, rfl⟩ := (FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells _ _ _ _ _).mp hp; dsimp only; omega
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; dsimp only; omega
    · exact ppBand_fit v h p hp
    · exact relC_fit v h 0 (Nat.zero_le _) p hp
  · intro p hp
    show ∀ k < v "D", p.1 ≠ v "dlogBase" + 1 + 3 * k ∧ p.1 ≠ mzBase v + k
    intro k hk
    simp only [List.mem_append, expC, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells,
      HoareLoop1Frame.products, relC] at hp
    rcases hp with ((((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) |
      ⟨i, hi, rfl⟩) <;> dsimp only <;> constructor <;> omega
  · intro p hp
    show p.1 < v "dim"
    simp only [List.mem_append] at hp
    rcases hp with hp | hp | hp
    · exact loopOut_fit v h x p hp
    · obtain ⟨k, hk, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp; dsimp only; omega
    · exact relC_fit v h 0 (Nat.zero_le _) p hp
  · intro p hp
    change p ∈ (zeroBandCells (mzBase v) (v "D") ++ wordCells (v "dlogBase" + 1) 3 (v "D") x) ++
      (expC v (v "y") ++ wordCells (v "dlogBase" + 0) 3 (v "D") 0 ++
        zeroBandCells (v "addrBase") (v "w1") ++ HoareLoop1Frame.products v ++ relC v 0) at hp
    simp only [expC, loopOutList, List.mem_append] at hp ⊢
    tauto
  · intro p hp
    show p ∈ (rail1C v ++ wordBandCells (mzBase v) (v "D") x) ++
      (expC v (v "y") ++ wordCells (v "dlogBase" + 0) 3 (v "D") 0 ++
        zeroBandCells (v "addrBase") (v "w1") ++ HoareLoop1Frame.products v ++ relC v 0)
    simp only [tailState, HoareLoop1Frame.products, List.mem_append, hac] at hp ⊢
    tauto


/-! ## §15 One window: seven statements, seven cell lists -/

/-- after the copy: the window's address is loaded -/
def st1 (v : String → Nat) (y j a : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrC v a ++ zeroBandCells (v "ppBase") (2 ^ v "w1") ++ relC v j
/-- after the low power product -/
def st2 (v : String → Nat) (y j a : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrLoC v a ++ addrHiC v a ++ ppLowP v a ++ ppHighZ v ++ ppRestZ v ++
    relC v j
/-- after the high power product (and after the diagonal phase flips) -/
def st3 (v : String → Nat) (y j a : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrLoC v a ++ addrHiC v a ++ ppLowP v a ++ ppHighP v a ++ ppRestZ v ++
    relC v j
/-- after the low release: its record slots are consumed -/
def st5 (v : String → Nat) (y j a : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrLoC v a ++ addrHiC v a ++ ppLowZ v ++ ppHighP v a ++ ppRestZ v ++
    relC' v j
/-- after the high release -/
def st6 (v : String → Nat) (y j a : Nat) : List (Nat × Bool) :=
  expC v y ++ rail1C v ++ addrLoC v a ++ addrHiC v a ++ ppLowZ v ++ ppHighZ v ++ ppRestZ v ++
    relC v (j + 1)

theorem st0_fit (v : String → Nat) (h : Layout v) (y j : Nat) (hj : j ≤ v "W1") :
    ∀ p ∈ tailState v y j, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (expC_fit v h y) (rail1C_fit v h)) (addrC_fit v h 0))
    (ppBand_fit v h)) (relC_fit v h j hj)

theorem st1_fit (v : String → Nat) (h : Layout v) (y j a : Nat) (hj : j ≤ v "W1") :
    ∀ p ∈ st1 v y j a, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (expC_fit v h y) (rail1C_fit v h)) (addrC_fit v h a))
    (ppBand_fit v h)) (relC_fit v h j hj)

theorem st2_fit (v : String → Nat) (h : Layout v) (y j a : Nat) (hj : j ≤ v "W1") :
    ∀ p ∈ st2 v y j a, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (expC_fit v h y)
    (rail1C_fit v h)) (addrLo_fit v h a)) (addrHi_fit v h a)) (ppLowP_fit v h a))
    (ppHighZ_fit v h)) (ppRestZ_fit v h)) (relC_fit v h j hj)

theorem st3_fit (v : String → Nat) (h : Layout v) (y j a : Nat) (hj : j ≤ v "W1") :
    ∀ p ∈ st3 v y j a, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (expC_fit v h y)
    (rail1C_fit v h)) (addrLo_fit v h a)) (addrHi_fit v h a)) (ppLowP_fit v h a))
    (ppHighP_fit v h a)) (ppRestZ_fit v h)) (relC_fit v h j hj)

theorem st5_fit (v : String → Nat) (h : Layout v) (y j a : Nat) (hj : j < v "W1") :
    ∀ p ∈ st5 v y j a, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (expC_fit v h y)
    (rail1C_fit v h)) (addrLo_fit v h a)) (addrHi_fit v h a)) (ppLowZ_fit v h))
    (ppHighP_fit v h a)) (ppRestZ_fit v h)) (relC'_fit v h j hj)

theorem st6_fit (v : String → Nat) (h : Layout v) (y j a : Nat) (hj : j < v "W1") :
    ∀ p ∈ st6 v y j a, p.1 < v "dim" :=
  fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (fit_app (expC_fit v h y)
    (rail1C_fit v h)) (addrLo_fit v h a)) (addrHi_fit v h a)) (ppLowZ_fit v h))
    (ppHighZ_fit v h)) (ppRestZ_fit v h)) (relC_fit v h (j + 1) hj)

theorem relHigh_eq (v : String → Nat) (h : Layout v) (j : Nat) :
    relHigh v j = PPRelease.ppReleaseCom (v "dim") (kH v) (v "addrBase" + kL v)
      (v "ppBase" + 2 ^ kL v) (relBase v j + wL v) PPRelease.lamCZ := by
  have hL : kL v < 2 ^ kL v := Nat.lt_two_pow_self
  have hcb : relBase v j + 2 ^ (v "w1" / 2) - v "w1" / 2 - 1 = relBase v j + wL v := by
    unfold wL kL at *; omega
  unfold relHigh
  rw [hcb]
  rfl

/-- the window's cell geometry, collected once -/
theorem step_geometry (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1") :
    v "expBase" + v "m" ≤ v "dlogBase" ∧ v "dlogBase" + 3 * v "D" ≤ v "addrBase" ∧
    v "addrBase" + v "w1" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "w1" ≤ v "dim" ∧
    kL v + kH v = v "w1" ∧ 2 ^ kL v + 2 ^ kH v ≤ 2 ^ v "w1" ∧ kL v < 2 ^ kL v ∧
    kH v < 2 ^ kH v ∧ v "ppBase" + 2 ^ v "w1" ≤ relBase v j ∧
    relBase v j + relStride v ≤ relBase v (j + 1) ∧ relStride v = wL v + wH v ∧
    relBase v j + relStride v ≤ v "dim" := by
  obtain ⟨g1, g2, g3, -, g5, g6, -, -, -, -, -, -, -, g14, g15, g16, g17⟩ :=
    window_geometry v h j hj
  obtain ⟨-, -, -, g4', g5', g6'⟩ := avoid_geometry v h j
  have hmul : relStride v ≤ (v "W1" - j) * relStride v :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨g1, g2, g3, h.pp_dim, g5, g6, g4', g5', g6', g14, g17, by omega⟩


/-! ## §16 The parsed row: writers, the whole triple, the block -/

/-- the parsed `assumes` of `tailAfterPrimes`: the first loop's seven factors, the record band
now the unit's whole declared width -/
def tailInput : Writer :=
  (((((HoareLoop1Contract.addressW.tensor HoareLoop1Contract.productW).tensor
    HoareLoop1Contract.exponentW).tensor (.ketE (.var "x0") (HoareLoop1Contract.dataBand 1))).tensor
    HoareLoop1Contract.operandW).tensor HoareLoop1Contract.carryW).tensor
    (.ketConst false (.range .q (.var "cb") widthE))

/-- the parsed `ensures`: the exponent kept, rail 1 of the dlog band cleared, the address and
power-product bands clean -/
def tailOutput : Writer :=
  ((HoareLoop1Contract.exponentW.tensor (.ketConst false (HoareLoop1Contract.dataBand 1))).tensor
    HoareLoop1Contract.addressW).tensor HoareLoop1Contract.productW

/-- The parsed row is the spectator-framed coherent family (`∀α`, `Σ z`); its row is proved in
`TailFramedRow`. The writers above describe one basis member and serve the cell lemmas. -/
theorem binders_shape : tailReq.binders = [("α", none)] := rfl

theorem input_cells (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hD : 2 ≤ v "D") :
    writerCells gDefs f c tailInput =
      zeroBandCells (v "addrBase") (v "w1") ++ HoareLoop1Frame.products v ++
        wordCells (v "expBase") 1 (v "m") (v "y") ++
        wordCells (v "dlogBase" + 1) 3 (v "D") (v "x0") ++
        wordCells (v "dlogBase" + 0) 3 (v "D") 0 ++ wordCells (v "dlogBase" + 2) 3 (v "D") 0 ++
        zeroBandCells (v "cb") (tailWidth v) := by
  obtain ⟨ha, hp, he⟩ := HoareLoop1Contract.band_cells f c v hv
  simp only [tailInput, writerCells_tensor, HoareLoop1Contract.operandW,
    HoareLoop1Contract.carryW]
  rw [ha, hp, he, HoareLoop1Contract.data_word f c v hv 1 (v "x0") _ (valN_var _ _ _ _ _ (hv "x0")),
    HoareLoop1Contract.data_zero f c v hv 0, HoareLoop1Contract.data_zero f c v hv 2,
    HoareLoop1Contract.range_zero f c _ _ (v "cb") (v "cb" + tailWidth v)
      (valN_var _ _ _ _ _ (hv "cb")) (width_value f c v hv hD), Nat.add_sub_cancel_left]

theorem output_cells (f : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    writerCells gDefs f c tailOutput =
      wordCells (v "expBase") 1 (v "m") (v "y") ++ wordCells (v "dlogBase" + 1) 3 (v "D") 0 ++
        zeroBandCells (v "addrBase") (v "w1") ++ HoareLoop1Frame.products v := by
  obtain ⟨ha, hp, he⟩ := HoareLoop1Contract.band_cells f c v hv
  simp only [tailOutput, writerCells_tensor]
  rw [he, HoareLoop1Contract.data_zero f c v hv 1, ha, hp]

theorem addrC_zero (v : String → Nat) (p : Nat × Bool) :
    p ∈ addrC v 0 ↔ p ∈ zeroBandCells (v "addrBase") (v "w1") := by
  simp only [addrC, FormalRV.Audit.Gidney2025.HoareLoop1CopyCells.mem_wordCells, mem_zeroBandCells,
    Nat.one_mul, Nat.zero_testBit]

/-- the unit's record band, split into the first loop's records, the readout band and the
release records -/
theorem record_pieces (v : String → Nat) (p : Nat × Bool) :
    (p ∈ HoareLoop1Frame.futureRecords v 0 → p ∈ zeroBandCells (v "cb") (tailWidth v)) ∧
    (p ∈ zeroBandCells (mzBase v) (v "D") → p ∈ zeroBandCells (v "cb") (tailWidth v)) ∧
    (p ∈ relC v 0 → p ∈ zeroBandCells (v "cb") (tailWidth v)) := by
  simp only [HoareLoop1Frame.futureRecords, HoareLoop1Frame.recordStart, relC, relBase, mzBase,
    tailWidth, mem_zeroBandCells, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨v "W1" * recordStride v + k, by omega, ?_⟩
    simp only [Prod.mk.injEq, and_true]; omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨v "W1" * recordStride v + v "D" + k, by omega, ?_⟩
    simp only [Prod.mk.injEq, and_true]; omega


def withInputs (v : String → Nat) (y x : Nat) : String → Nat
  | "y" => y
  | "x0" => x
  | s => v s

theorem input_values (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (y x : Nat) :
    ∀ s, ((c.withVar "y" (y : ℂ)).withVar "x0" (x : ℂ)).lookupVar s = (withInputs v y x s : ℂ) := by
  intro s
  by_cases hy : s = "y"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withInputs]
  by_cases hx : s = "x0"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withInputs]
  simpa [Ctx.withVar, Ctx.lookupVar, withInputs, hy, hx, Ne.symm hy, Ne.symm hx] using! hv s


#verify_clean input_cells
#verify_clean output_cells
#verify_clean loop1_requires
#verify_clean mz_step
#verify_clean copy_core
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareTailRow
