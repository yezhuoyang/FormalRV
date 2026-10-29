import FormalRV.Audit.Textbook.Semantic.Arithmetic.Adders.ChainAdder
import FormalRV.QParamSpec.Triple.SpecTripleCallFrame

/-!
# Textbook Shor: the `condAdd` row from its `prepMasked` and `adder` callee rows

This module proves the `condAdd` row for the circuit `caPM ⨾ adder ⨾ caPM`, `condAdd_from_chain`, from
`prepMasked_correct` (called twice) and `adder_correct_via_chain` (the `adder` row, itself chained from
`majChain`/`umaChainRev`), through the cell-level call rule `CellStep.ofCall`, and closes it on the
corpus's own lowering (`condAdd_meets_its_spec`, `condAdd_row_is_satisfiable`). Nothing about the
adder's arithmetic is re-proved; only its locality (`cuccaro_adder_within`) and well-typedness
(`cuccaro_n_bit_adder_full_wellTyped`) are cited. Changing any `ensures` text in `prepMasked`, `adder`,
`majChain` or `umaChainRev` breaks this module. `ChainCAddModN` consumes the row.

## Why the sequence rules do not fit

Every link above `adder` is a call with a frame: the callee's block binds its own variables (`adder` binds
`u`, `v` under `n`; `prepMasked` binds `u`, `f` under `bits`), names its own wires (the adder never mentions
the `flag` wire `condAdd` carries through it), and is instantiated at different values at each call site
(the second `prepMasked` sees `u = f·cst`). `seqBasisWriter` needs A's post to be B's pre as one parsed
assertion in one context, and no such assertion exists between `condAdd`'s three statements. The
composition is therefore on cells: a callee's row, read through `specTriple_meets`, fixes the output bit
on the wires the callee's `ensures` names, for any instantiation of its binders, and `CellStep.ofCall`
turns that into a step on the caller's cell list, with the frame (`hframe`) and locality (`hcongr`) of the
callee circuit as the only extra input.

## The shape

`caCells B bits FL odd even fl` is the caller's cell list at each of the four states: `(B,0)`, the odd band
`odd`, the even band `even` and `(FL, fl)`. State 0 is the parsed `assumes` (`ca_assumes_cells`), state 3
the parsed `ensures` (`ca_ensures_cells`); `pm_link` and `adder_link` are the three steps, each a
`CellStep.ofCall` whose `Lpre` is the callee's own `writerCells` at the callee's instantiated context and
whose `hpostW` is the callee's row.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Arithmetic

/-! ## §1  the three cell shapes — the caller's window, the callee's windows -/

/-- the `condAdd` window as a cell list: carry, odd band, even band, flag. -/
def caCells (B bits FL odd even : Nat) (fl : Bool) : List (Nat × Bool) :=
  [(B, false)] ++ (List.range bits).map (fun i => (B + 1 + 2*i, Nat.testBit odd i))
    ++ (List.range bits).map (fun i => (B + 2 + 2*i, Nat.testBit even i)) ++ [(FL, fl)]

/-- the `prepMasked` window: flag, even band. -/
def pmCells (B bits FL u : Nat) (fl : Bool) : List (Nat × Bool) :=
  [(FL, fl)] ++ (List.range bits).map (fun i => (B + 2 + 2*i, Nat.testBit u i))

/-- the `adder` window: carry, odd band (`v`), even band (`u`). -/
def adCells (B bits u v : Nat) : List (Nat × Bool) :=
  [(B, false)] ++ (List.range bits).map (fun i => (B + 1 + 2*i, Nat.testBit v i))
    ++ (List.range bits).map (fun i => (B + 2 + 2*i, Nat.testBit u i))

theorem mem_caCells (B bits FL odd even : Nat) (fl : Bool) (p : Nat × Bool) :
    p ∈ caCells B bits FL odd even fl ↔
      p = (B, false)
      ∨ (∃ i, i < bits ∧ (B + 1 + 2*i, Nat.testBit odd i) = p)
      ∨ (∃ i, i < bits ∧ (B + 2 + 2*i, Nat.testBit even i) = p)
      ∨ p = (FL, fl) := by
  simp only [caCells, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range, or_assoc]

theorem mem_pmCells (B bits FL u : Nat) (fl : Bool) (p : Nat × Bool) :
    p ∈ pmCells B bits FL u fl ↔
      p = (FL, fl) ∨ (∃ i, i < bits ∧ (B + 2 + 2*i, Nat.testBit u i) = p) := by
  simp only [pmCells, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range]

theorem mem_adCells (B bits u v : Nat) (p : Nat × Bool) :
    p ∈ adCells B bits u v ↔
      p = (B, false)
      ∨ (∃ i, i < bits ∧ (B + 1 + 2*i, Nat.testBit v i) = p)
      ∨ (∃ i, i < bits ∧ (B + 2 + 2*i, Nat.testBit u i) = p) := by
  simp only [adCells, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range, or_assoc]

theorem caCells_dim (B bits FL odd even : Nat) (fl : Bool) (dim : Nat)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    ∀ p ∈ caCells B bits FL odd even fl, p.1 < dim := by
  rintro ⟨w, b⟩ hp
  simp only [mem_caCells, Prod.mk.injEq] at hp
  change w < dim
  rcases hp with ⟨h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem pmCells_dim (B bits FL u : Nat) (fl : Bool) (dim : Nat)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    ∀ p ∈ pmCells B bits FL u fl, p.1 < dim := by
  rintro ⟨w, b⟩ hp
  simp only [mem_pmCells, Prod.mk.injEq] at hp
  change w < dim
  rcases hp with ⟨h1, _⟩ | ⟨i, hi, h1, _⟩ <;> omega

theorem adCells_dim (B bits u v : Nat) (dim : Nat) (hdim : B + 2*bits + 1 ≤ dim) :
    ∀ p ∈ adCells B bits u v, p.1 < dim := by
  rintro ⟨w, b⟩ hp
  simp only [mem_adCells, Prod.mk.injEq] at hp
  change w < dim
  rcases hp with ⟨h1, _⟩ | ⟨i, hi, h1, _⟩ | ⟨i, hi, h1, _⟩ <;> omega

theorem caCells_consistent (B bits FL odd even : Nat) (fl : Bool)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) :
    Consistent (caCells B bits FL odd even fl) := by
  rintro ⟨w, b⟩ hp ⟨w', b'⟩ hq hpq
  simp only [mem_caCells, Prod.mk.injEq] at hp hq
  change w = w' at hpq
  change b = b'
  rcases hp with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases hq with ⟨g1, g2⟩ | ⟨j, hj, g1, g2⟩ | ⟨j, hj, g1, g2⟩ | ⟨g1, g2⟩ <;>
  subst h2 <;> subst g2 <;>
  first | rfl | (exfalso; omega) | (rw [show i = j by omega])

theorem pmCells_consistent (B bits FL u : Nat) (fl : Bool)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) :
    Consistent (pmCells B bits FL u fl) := by
  rintro ⟨w, b⟩ hp ⟨w', b'⟩ hq hpq
  simp only [mem_pmCells, Prod.mk.injEq] at hp hq
  change w = w' at hpq
  change b = b'
  rcases hp with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ <;>
  rcases hq with ⟨g1, g2⟩ | ⟨j, hj, g1, g2⟩ <;>
  subst h2 <;> subst g2 <;>
  first | rfl | (exfalso; omega) | (rw [show i = j by omega])

theorem adCells_consistent (B bits u v : Nat) : Consistent (adCells B bits u v) := by
  rintro ⟨w, b⟩ hp ⟨w', b'⟩ hq hpq
  simp only [mem_adCells, Prod.mk.injEq] at hp hq
  change w = w' at hpq
  change b = b'
  rcases hp with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ <;>
  rcases hq with ⟨g1, g2⟩ | ⟨j, hj, g1, g2⟩ | ⟨j, hj, g1, g2⟩ <;>
  subst h2 <;> subst g2 <;>
  first | rfl | (exfalso; omega) | (rw [show i = j by omega])

/-! ## §2  the parsed writers, named, and their cells -/

/-- `prepMasked`'s `assumes` writer — as `prepMasked_assumes` states it. -/
def pmAssumesW : Writer :=
  (Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))).tensor
    (Writer.ketE (.var "u") pmBand)

/-- `prepMasked`'s `ensures` writer — as `prepMasked_ensures` states it. -/
def pmEnsuresW : Writer :=
  (Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))).tensor
    (Writer.ketE (SExpr.app "xorN" [.var "bits", .var "u", SExpr.mul (.var "f") (.var "cst")])
      pmBand)

theorem pmAssumesW_is_pinned : shPrepMaskedReq.assumes = some { ket := .w pmAssumesW } :=
  prepMasked_assumes
theorem pmEnsuresW_is_pinned : shPrepMaskedReq.ensures = some { ket := .w pmEnsuresW } :=
  prepMasked_ensures

/-- `adder`'s `assumes` writer — as `adder_assumes` states it (`postW` is its `ensures`). -/
def adAssumesW : Writer :=
  Writer.tensor
    (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
      (Writer.ketE (.var "v")
        (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
          (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
    (Writer.ketE (.var "u")
      (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
        (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
        (.lit 2)))

theorem adAssumesW_is_pinned : shAdderReq.assumes = some { ket := .w adAssumesW } :=
  adder_assumes
theorem adEnsuresW_is_pinned : shAdderReq.ensures = some { ket := .w postW } :=
  adder_ensures

theorem ca_assumes_cells (Fc : Nat) (cc : Ctx) (B bits FL ju jf : Nat)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (hfc : cc.lookupVar "flag" = (FL : ℂ))
    (huc : cc.lookupVar "u" = ((ju : Nat) : ℂ)) (hfvc : cc.lookupVar "f" = ((jf : Nat) : ℂ)) :
    writerCells shDefs Fc cc caAssumesW = caCells B bits FL ju 0 (Nat.testBit jf 0) := by
  have hb := valN_var shDefs Fc cc "base" B hbc
  have hn := valN_var shDefs Fc cc "bits" bits hnc
  have hbo : Band.wires shDefs Fc cc caOdd = strideWires (B+1) 2 bits :=
    wires_ca_odd shDefs Fc cc B bits hb hn
  have hbe : Band.wires shDefs Fc cc caEven = strideWires (B+2) 2 bits :=
    wires_pc shDefs Fc cc B bits hb hn
  rw [caAssumesW]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs Fc cc false _ B (wires_carry shDefs Fc cc B hb),
      cellsEq_ketE_stride shDefs Fc cc _ _ (B+1) 2 bits ju hbo
        (valN_toN (valN_var shDefs Fc cc "u" ju huc)),
      cellsEq_ketConst_stride shDefs Fc cc false _ (B+2) 2 bits hbe,
      cellsEq_ketE_one shDefs Fc cc _ _ FL jf
        (wires_one_q shDefs Fc cc _ FL (valN_var shDefs Fc cc "flag" FL hfc))
        (valN_toN (valN_var shDefs Fc cc "f" jf hfvc))]
  simp only [caCells, Nat.zero_testBit]

theorem ca_ensures_cells (Fc : Nat) (cc : Ctx) (B bits FL C ju jf : Nat)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (hcc : cc.lookupVar "cst" = (C : ℂ)) (hfc : cc.lookupVar "flag" = (FL : ℂ))
    (huc : cc.lookupVar "u" = ((ju : Nat) : ℂ)) (hfvc : cc.lookupVar "f" = ((jf : Nat) : ℂ)) :
    writerCells shDefs Fc cc caEnsuresW
      = caCells B bits FL ((ju + jf*C) % 2^bits) 0 (Nat.testBit jf 0) := by
  have hb := valN_var shDefs Fc cc "base" B hbc
  have hn := valN_var shDefs Fc cc "bits" bits hnc
  have hbo : Band.wires shDefs Fc cc caOdd = strideWires (B+1) 2 bits :=
    wires_ca_odd shDefs Fc cc B bits hb hn
  have hbe : Band.wires shDefs Fc cc caEven = strideWires (B+2) 2 bits :=
    wires_pc shDefs Fc cc B bits hb hn
  have hV : toN (SExpr.evalF shDefs Fc cc
      (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "f") (.var "cst")))
        (SExpr.pow (.lit 2) (.var "bits")))) = (ju + jf*C) % 2^bits :=
    valN_toN (valN_mod _ _ _ _ _ (ju + jf*C) (2^bits)
      (evalF_add_nat _ _ _ _ _ ju (jf*C) (valN_var _ _ _ _ _ huc)
        (evalF_mul_nat _ _ _ _ _ jf C (valN_var _ _ _ _ _ hfvc) (valN_var _ _ _ _ _ hcc)))
      (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn) (Nat.two_pow_pos bits))
  rw [caEnsuresW, caEnsuresWG]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs Fc cc false _ B (wires_carry shDefs Fc cc B hb),
      cellsEq_ketE_stride shDefs Fc cc _ _ (B+1) 2 bits _ hbo hV,
      cellsEq_ketConst_stride shDefs Fc cc false _ (B+2) 2 bits hbe,
      cellsEq_ketE_one shDefs Fc cc _ _ FL jf
        (wires_one_q shDefs Fc cc _ FL (valN_var shDefs Fc cc "flag" FL hfc))
        (valN_toN (valN_var shDefs Fc cc "f" jf hfvc))]
  simp only [caCells, Nat.zero_testBit]

theorem pm_assumes_cells (Fc : Nat) (cc : Ctx) (B bits FL u f : Nat)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (hfc : cc.lookupVar "flag" = (FL : ℂ))
    (huc : cc.lookupVar "u" = ((u : Nat) : ℂ)) (hfvc : cc.lookupVar "f" = ((f : Nat) : ℂ)) :
    writerCells shDefs Fc cc pmAssumesW = pmCells B bits FL u (Nat.testBit f 0) := by
  have hb := valN_var shDefs Fc cc "base" B hbc
  have hn := valN_var shDefs Fc cc "bits" bits hnc
  have hbp : Band.wires shDefs Fc cc pmBand = strideWires (B+2) 2 bits :=
    wires_pc shDefs Fc cc B bits hb hn
  rw [pmAssumesW, writerCells_tensor,
      cellsEq_ketE_one shDefs Fc cc _ _ FL f
        (wires_one_q shDefs Fc cc _ FL (valN_var shDefs Fc cc "flag" FL hfc))
        (valN_toN (valN_var shDefs Fc cc "f" f hfvc)),
      cellsEq_ketE_stride shDefs Fc cc _ _ (B+2) 2 bits u hbp
        (valN_toN (valN_var shDefs Fc cc "u" u huc))]
  rfl

theorem pm_ensures_cells (Fc : Nat) (cc : Ctx) (B bits FL C u f : Nat)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (hcc : cc.lookupVar "cst" = (C : ℂ)) (hfc : cc.lookupVar "flag" = (FL : ℂ))
    (huc : cc.lookupVar "u" = ((u : Nat) : ℂ)) (hfvc : cc.lookupVar "f" = ((f : Nat) : ℂ)) :
    writerCells shDefs (Fc + (bits+1)) cc pmEnsuresW
      = pmCells B bits FL (xorNN bits u (f*C)) (Nat.testBit f 0) := by
  have hb := valN_var shDefs (Fc + (bits+1)) cc "base" B hbc
  have hn := valN_var shDefs (Fc + (bits+1)) cc "bits" bits hnc
  have hbp : Band.wires shDefs (Fc + (bits+1)) cc pmBand = strideWires (B+2) 2 bits :=
    wires_pc shDefs (Fc + (bits+1)) cc B bits hb hn
  have hx : SExpr.evalF shDefs (Fc + (bits+1)) cc
      (SExpr.app "xorN" [.var "bits", .var "u", SExpr.mul (.var "f") (.var "cst")])
      = ((xorNN bits u (f*C) : Nat) : ℂ) :=
    sh_xorN_value u (f*C) bits Fc cc _ _ _
      (fun F' => valN_var shDefs F' cc "bits" bits hnc)
      (fun F' => valN_var shDefs F' cc "u" u huc)
      (fun F' => evalF_mul_nat shDefs F' cc _ _ f C
        (valN_var shDefs F' cc "f" f hfvc) (valN_var shDefs F' cc "cst" C hcc))
  rw [pmEnsuresW, writerCells_tensor,
      cellsEq_ketE_one shDefs (Fc + (bits+1)) cc _ _ FL f
        (wires_one_q shDefs (Fc + (bits+1)) cc _ FL
          (valN_var shDefs (Fc + (bits+1)) cc "flag" FL hfc))
        (valN_toN (valN_var shDefs (Fc + (bits+1)) cc "f" f hfvc)),
      cellsEq_ketE_stride shDefs (Fc + (bits+1)) cc _ _ (B+2) 2 bits _ hbp (valN_toN hx)]
  rfl

theorem ad_assumes_cells (Fc : Nat) (cc : Ctx) (B N u v : Nat)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "n" = (N : ℂ))
    (huc : cc.lookupVar "u" = ((u : Nat) : ℂ)) (hvc : cc.lookupVar "v" = ((v : Nat) : ℂ)) :
    writerCells shDefs Fc cc adAssumesW = adCells B N u v := by
  have hb := valN_var shDefs Fc cc "base" B hbc
  have hn := valN_var shDefs Fc cc "n" N hnc
  rw [adAssumesW]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs Fc cc false _ B (wires_carry shDefs Fc cc B hb),
      cellsEq_ketE_stride shDefs Fc cc _ _ (B+1) 2 N v (wires_odd shDefs Fc cc B N hb hn)
        (valN_toN (valN_var shDefs Fc cc "v" v hvc)),
      cellsEq_ketE_stride shDefs Fc cc _ _ (B+2) 2 N u (wires_even shDefs Fc cc B N hb hn)
        (valN_toN (valN_var shDefs Fc cc "u" u huc))]
  rfl

theorem ad_ensures_cells (Fc : Nat) (cc : Ctx) (B N u v : Nat)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "n" = (N : ℂ))
    (huc : cc.lookupVar "u" = ((u : Nat) : ℂ)) (hvc : cc.lookupVar "v" = ((v : Nat) : ℂ)) :
    writerCells shDefs Fc cc postW = adCells B N u ((u + v) % 2^N) := by
  have hb := valN_var shDefs Fc cc "base" B hbc
  have hn := valN_var shDefs Fc cc "n" N hnc
  have hV : toN (SExpr.evalF shDefs Fc cc
      (SExpr.mod (SExpr.add (.var "u") (.var "v")) (SExpr.pow (.lit 2) (.var "n"))))
      = (u + v) % 2^N :=
    valN_toN (valN_mod _ _ _ _ _ (u + v) (2^N)
      (evalF_add_nat _ _ _ _ _ u v (valN_var _ _ _ _ _ huc) (valN_var _ _ _ _ _ hvc))
      (valN_pow _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hn) (Nat.two_pow_pos N))
  rw [postW]
  simp only [writerCells_tensor]
  rw [cellsEq_ketConst_one shDefs Fc cc false _ B (wires_carry shDefs Fc cc B hb),
      cellsEq_ketE_stride shDefs Fc cc _ _ (B+1) 2 N _ (wires_odd shDefs Fc cc B N hb hn) hV,
      cellsEq_ketE_stride shDefs Fc cc _ _ (B+2) 2 N u (wires_even shDefs Fc cc B N hb hn)
        (valN_toN (valN_var shDefs Fc cc "u" u huc))]
  rfl

/-! ## §3  the `prepMasked` circuit is a pair channel -/

theorem caPM_pair (dim B C FL bits : Nat) (hfd : FL < dim) (hdim : B + 2*bits + 1 ≤ dim)
    (hoff : ∀ i, i < bits → FL ≠ B + 2*i + 2) :
    IsPairChannel dim (caPM dim B C FL bits) (pmF B C FL bits) := by
  refine IsPairChannel.loop (pmCell dim 0 B C FL) (pmAct B C FL) (List.range bits) ?_
  intro k hk
  rw [List.mem_range] at hk
  show IsPairChannel dim
    (if Nat.testBit C k then Com.embedU (BaseUCom.CNOT (0 + FL) (0 + (B + 2*k + 2)))
      else Com.cskip)
    (fun f => if Nat.testBit C k then update f (B + 2*k + 2) (xor (f (B + 2*k + 2)) (f FL))
      else f)
  by_cases hb : Nat.testBit C k = true
  · simp only [if_pos hb, Nat.zero_add]
    exact IsPairChannel.cnot dim FL (B + 2*k + 2) hfd (by omega) (hoff k hk)
  · simp only [if_neg hb]
    exact IsPairChannel.cskip dim

/-! ## §4  The links — each a `CellStep.ofCall` on the CALLEE's row -/

/-- `prepMasked` as a step on the caller's cells.  `Lpre` is `prepMasked`'s OWN `assumes`
    cells at the instantiated context; `hpostW` is `prepMasked_correct` read through
    `specTriple_meets`.  `e` is whatever value has the bits of `xorN bits u (f·cst)` —
    the caller supplies the bit identity it needs (`0 ⊕ x = x`, `x ⊕ x = 0`). -/
theorem pm_link (F : Nat) (cc : Ctx) (dim bits B C FL : Nat) (u odd jf : Nat)
    (hbc : cc.lookupVar "base" = (B : ℂ)) (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (hcc : cc.lookupVar "cst" = (C : ℂ)) (hfc : cc.lookupVar "flag" = (FL : ℂ))
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim)
    (hu : u < 2^bits) (hjf2 : jf < 2)
    (e : Nat) (he : ∀ i, i < bits → Nat.testBit e i = Nat.testBit (xorNN bits u (jf*C)) i) :
    CellStep dim (caPM dim B C FL bits)
      (caCells B bits FL odd u (Nat.testBit jf 0))
      (caCells B bits FL odd e (Nat.testBit jf 0)) := by
  have hoff : ∀ i, i < bits → FL ≠ B + 2*i + 2 := fun i hi => by omega
  have hoff' : ∀ i, i < bits → FL ≠ (B+2) + 2*i := fun i hi => by omega
  have hpair : IsPairChannel dim (caPM dim B C FL bits) (pmF B C FL bits) :=
    caPM_pair dim B C FL bits hfd hdim hoff
  -- THE CALLEE ROW, read on cells
  have hm := specTriple_meets (wpre := pmAssumesW) (wpost := pmEnsuresW)
    pmAssumesW_is_pinned rfl rfl pmEnsuresW_is_pinned rfl rfl hpair
    (prepMasked_correct F cc dim bits B C FL hnc hbc hcc hfc hoff' hdim hfd)
  rw [prepMasked_binders] at hm
  have hu' : u < toN (SExpr.evalF shDefs (F + (bits+1)) cc
      (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow shDefs (F + (bits+1)) cc _ _ 2 bits (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hnc))]
    exact hu
  have hjf' : jf < toN (SExpr.evalF shDefs (F + (bits+1))
      (cc.withVar "u" ((u : Nat) : ℂ)) (SExpr.lit 2)) := by
    rw [valN_toN (evalF_lit_any shDefs (F + (bits+1)) (cc.withVar "u" ((u : Nat) : ℂ)) 2)]
    exact hjf2
  set cc1 := (cc.withVar "u" ((u : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hcc1
  have hbc1 : cc1.lookupVar "base" = (B : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc
  have hnc1 : cc1.lookupVar "bits" = (bits : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hcc1' : cc1.lookupVar "cst" = (C : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hcc
  have hfc1 : cc1.lookupVar "flag" = (FL : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc
  have huc1 : cc1.lookupVar "u" = ((u : Nat) : ℂ) := by
    rw [hcc1]; simp [Ctx.withVar, Ctx.lookupVar]
  have hfvc1 : cc1.lookupVar "f" = ((jf : Nat) : ℂ) := by rw [hcc1]; rfl
  have hm' : (∀ p ∈ writerCells shDefs (F + (bits+1)) cc1 pmEnsuresW, p.1 < dim) →
      ∀ p ∈ writerCells shDefs (F + (bits+1)) cc1 pmEnsuresW,
        pmF B C FL bits (basisOf shDefs (F + (bits+1)) cc1 pmAssumesW (fun _ => false)) p.1
          = p.2 :=
    hm u hu' jf hjf'
  have hAc := pm_assumes_cells (F + (bits+1)) cc1 B bits FL u jf hbc1 hnc1 hfc1 huc1 hfvc1
  have hEc := pm_ensures_cells F cc1 B bits FL C u jf hbc1 hnc1 hcc1' hfc1 huc1 hfvc1
  rw [hEc] at hm'
  have hm'' := hm' (pmCells_dim B bits FL _ _ dim hdim hfd)
  refine CellStep.ofCall (caPM dim B C FL bits) (pmF B C FL bits) hpair
    (fun q => q = FL ∨ ∃ i, i < bits ∧ q = B + 2*i + 2) ?hcongr ?hframe _ _
    (writerCells shDefs (F + (bits+1)) cc1 pmAssumesW)
    (basisOf shDefs (F + (bits+1)) cc1 pmAssumesW (fun _ => false))
    (caCells_dim B bits FL odd u _ dim hdim hfd) (caCells_dim B bits FL odd e _ dim hdim hfd)
    ?hW ?hpre (basisOf_meets shDefs _ cc1 pmAssumesW rfl ?hcons (fun _ => false))
    ?hpostW ?hpostF
  case hcongr =>
    intro f f' hff q hq
    rcases hq with hq | ⟨i, hi, hq⟩
    · rw [hq, pmF_off B C FL bits f FL hoff, pmF_off B C FL bits f' FL hoff]
      exact hff FL (Or.inl rfl)
    · rw [hq, pmF_at B C FL bits f i hi hoff, pmF_at B C FL bits f' i hi hoff,
          hff (B + 2*i + 2) (Or.inr ⟨i, hi, rfl⟩), hff FL (Or.inl rfl)]
  case hframe =>
    intro f q hq
    exact pmF_off B C FL bits f q (fun i hi h => hq (Or.inr ⟨i, hi, h⟩))
  case hW =>
    rw [hAc]
    intro q hq
    rcases hq with hq | ⟨i, hi, hq⟩
    · exact ⟨(FL, Nat.testBit jf 0), (mem_pmCells B bits FL u _ _).2 (Or.inl rfl), hq.symm⟩
    · exact ⟨(B + 2 + 2*i, Nat.testBit u i),
        (mem_pmCells B bits FL u _ _).2 (Or.inr ⟨i, hi, rfl⟩), by rw [hq]; show B + 2 + 2*i = _; omega⟩
  case hpre =>
    rw [hAc]
    intro p hp
    rw [mem_pmCells] at hp
    rw [mem_caCells]
    rcases hp with hp | ⟨i, hi, hp⟩
    · exact Or.inr (Or.inr (Or.inr hp))
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hp⟩))
  case hcons =>
    rw [hAc]
    exact pmCells_consistent B bits FL u _ hFLout
  case hpostW =>
    intro p hp hW
    rw [mem_caCells] at hp
    rcases hp with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
    · exfalso
      have hW' : B = FL ∨ ∃ j, j < bits ∧ B = B + 2*j + 2 := hW
      rcases hW' with h | ⟨j, hj, h⟩ <;> omega
    · exfalso
      have hW' : B + 1 + 2*i = FL ∨ ∃ j, j < bits ∧ B + 1 + 2*i = B + 2*j + 2 := hW
      rcases hW' with h | ⟨j, hj, h⟩ <;> omega
    · have := hm'' (B + 2 + 2*i, Nat.testBit (xorNN bits u (jf*C)) i)
        ((mem_pmCells B bits FL _ _ _).2 (Or.inr ⟨i, hi, rfl⟩))
      show pmF B C FL bits _ (B + 2 + 2*i) = Nat.testBit e i
      rw [he i hi]
      exact this
    · exact hm'' (FL, Nat.testBit jf 0) ((mem_pmCells B bits FL _ _ _).2 (Or.inl rfl))
  case hpostF =>
    intro p hp hnW
    rw [mem_caCells] at hp ⊢
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨i, hi, hp⟩)
    · exfalso
      subst hp
      apply hnW
      show B + 2 + 2*i = FL ∨ ∃ j, j < bits ∧ B + 2 + 2*i = B + 2*j + 2
      exact Or.inr ⟨i, hi, by omega⟩
    · exfalso
      subst hp
      apply hnW
      show FL = FL ∨ ∃ j, j < bits ∧ FL = B + 2*j + 2
      exact Or.inl rfl

/-- `adder` as a step on the caller's cells.  The callee binds `n := bits`; its `assumes` cells
    are the carry + both bands (no flag), its `ensures` is `postW` — the row is
    `adder_correct_via_chain`, i.e. the `majChain`/`umaChainRev` chain.  The flag rides through
    by the adder's LOCALITY (`cuccaro_adder_within`). -/
theorem adder_link (F : Nat) (cc : Ctx) (dim bits B FL : Nat) (u v : Nat) (fl : Bool)
    (hbc : cc.lookupVar "base" = (B : ℂ))
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim)
    (hu : u < 2^bits) (hv : v < 2^bits)
    (o : Nat) (ho : ∀ i, i < bits → Nat.testBit o i = Nat.testBit ((u + v) % 2^bits) i) :
    CellStep dim (gateCom dim (cuccaro_n_bit_adder_full bits B))
      (caCells B bits FL v u fl) (caCells B bits FL o u fl) := by
  have hwt : Gate.WellTyped dim (cuccaro_n_bit_adder_full bits B) :=
    cuccaro_n_bit_adder_full_wellTyped bits B dim hdim
  have hpair := IsPairChannel.gateCom dim _ hwt
  have hwithin := cuccaro_adder_within bits B B (B + 2*bits + 1) le_rfl le_rfl
  -- the call binds the callee's parameter `n`
  set c2 := cc.withVar "n" ((bits : Nat) : ℂ) with hc2
  have hnc2 : c2.lookupVar "n" = (bits : ℂ) := by rw [hc2]; rfl
  have hbc2 : c2.lookupVar "base" = (B : ℂ) := by
    rw [hc2]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc
  -- THE CALLEE ROW, read on cells
  have hm := specTriple_meets (wpre := adAssumesW) (wpost := postW)
    adAssumesW_is_pinned rfl rfl adEnsuresW_is_pinned rfl rfl hpair
    (adder_correct_via_chain F c2 dim bits B hnc2 hbc2 hdim)
  rw [adder_binders] at hm
  have hu' : u < toN (SExpr.evalF shDefs (F + (2*bits+1)) c2
      (SExpr.pow (.lit 2) (.var "n"))) := by
    rw [valN_toN (valN_pow shDefs (F + (2*bits+1)) c2 _ _ 2 bits (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hnc2))]
    exact hu
  have hn2u : (c2.withVar "u" ((u : Nat) : ℂ)).lookupVar "n" = (bits : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hnc2
  have hv' : v < toN (SExpr.evalF shDefs (F + (2*bits+1)) (c2.withVar "u" ((u : Nat) : ℂ))
      (SExpr.pow (.lit 2) (.var "n"))) := by
    rw [valN_toN (valN_pow shDefs (F + (2*bits+1)) (c2.withVar "u" ((u : Nat) : ℂ)) _ _ 2 bits
      (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn2u))]
    exact hv
  set cc2 := (c2.withVar "u" ((u : Nat) : ℂ)).withVar "v" ((v : Nat) : ℂ) with hcc2
  have hbc3 : cc2.lookupVar "base" = (B : ℂ) := by
    rw [hcc2]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc2
  have hnc3 : cc2.lookupVar "n" = (bits : ℂ) := by
    rw [hcc2]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc2
  have huc3 : cc2.lookupVar "u" = ((u : Nat) : ℂ) := by
    rw [hcc2]; simp [Ctx.withVar, Ctx.lookupVar]
  have hvc3 : cc2.lookupVar "v" = ((v : Nat) : ℂ) := by rw [hcc2]; rfl
  have hm' : (∀ p ∈ writerCells shDefs (F + (2*bits+1)) cc2 postW, p.1 < dim) →
      ∀ p ∈ writerCells shDefs (F + (2*bits+1)) cc2 postW,
        Gate.applyNat (cuccaro_n_bit_adder_full bits B)
          (basisOf shDefs (F + (2*bits+1)) cc2 adAssumesW (fun _ => false)) p.1 = p.2 :=
    hm u hu' v hv'
  have hAc := ad_assumes_cells (F + (2*bits+1)) cc2 B bits u v hbc3 hnc3 huc3 hvc3
  have hEc := ad_ensures_cells (F + (2*bits+1)) cc2 B bits u v hbc3 hnc3 huc3 hvc3
  rw [hEc] at hm'
  have hm'' := hm' (adCells_dim B bits u _ dim hdim)
  refine CellStep.ofCall (gateCom dim (cuccaro_n_bit_adder_full bits B))
    (Gate.applyNat (cuccaro_n_bit_adder_full bits B)) hpair
    (fun q => B ≤ q ∧ q < B + 2*bits + 1) ?hcongr ?hframe _ _
    (writerCells shDefs (F + (2*bits+1)) cc2 adAssumesW)
    (basisOf shDefs (F + (2*bits+1)) cc2 adAssumesW (fun _ => false))
    (caCells_dim B bits FL v u fl dim hdim hfd) (caCells_dim B bits FL o u fl dim hdim hfd)
    ?hW ?hpre (basisOf_meets shDefs _ cc2 adAssumesW rfl ?hcons (fun _ => false))
    ?hpostW ?hpostF
  case hcongr =>
    intro f f' hff q hq
    obtain ⟨h1, h2⟩ := hq
    exact applyNat_congr_within B (B + 2*bits + 1) _ hwithin f f'
      (fun q h1 h2 => hff q ⟨h1, h2⟩) q h1 h2
  case hframe =>
    intro f q hq
    have hq' : ¬ (B ≤ q ∧ q < B + 2*bits + 1) := hq
    exact applyNat_frame_out B (B + 2*bits + 1) _ hwithin f q (by omega)
  case hW =>
    rw [hAc]
    intro q hq
    obtain ⟨h1, h2⟩ := hq
    obtain ⟨d, rfl⟩ : ∃ d, q = B + d := ⟨q - B, by omega⟩
    obtain ⟨m, hmd | hmd⟩ := Nat.even_or_odd' d
    · subst hmd
      cases m with
      | zero => exact ⟨(B, false), (mem_adCells B bits u v _).2 (Or.inl rfl), by omega⟩
      | succ m' =>
        exact ⟨(B + 2 + 2*m', Nat.testBit u m'),
          (mem_adCells B bits u v _).2 (Or.inr (Or.inr ⟨m', by omega, rfl⟩)),
          by show B + 2 + 2*m' = B + 2*(m'+1); omega⟩
    · subst hmd
      exact ⟨(B + 1 + 2*m, Nat.testBit v m),
        (mem_adCells B bits u v _).2 (Or.inr (Or.inl ⟨m, by omega, rfl⟩)),
        by show B + 1 + 2*m = B + (2*m+1); omega⟩
  case hpre =>
    rw [hAc]
    intro p hp
    rw [mem_adCells] at hp
    rw [mem_caCells]
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨i, hi, hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hp⟩))
  case hcons =>
    rw [hAc]
    exact adCells_consistent B bits u v
  case hpostW =>
    intro p hp hW
    rw [mem_caCells] at hp
    rcases hp with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
    · exact hm'' (B, false) ((mem_adCells B bits u _ _).2 (Or.inl rfl))
    · have := hm'' (B + 1 + 2*i, Nat.testBit ((u + v) % 2^bits) i)
        ((mem_adCells B bits u _ _).2 (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
      show Gate.applyNat _ _ (B + 1 + 2*i) = Nat.testBit o i
      rw [ho i hi]
      exact this
    · exact hm'' (B + 2 + 2*i, Nat.testBit u i)
        ((mem_adCells B bits u _ _).2 (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
    · exfalso
      have hW' : B ≤ FL ∧ FL < B + 2*bits + 1 := hW
      omega
  case hpostF =>
    intro p hp hnW
    rw [mem_caCells] at hp ⊢
    rcases hp with hp | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hp
    · exfalso; subst hp; apply hnW
      show B ≤ B ∧ B < B + 2*bits + 1
      omega
    · exfalso; subst hp; apply hnW
      show B ≤ B + 1 + 2*i ∧ B + 1 + 2*i < B + 2*bits + 1
      omega
    · exfalso; subst hp; apply hnW
      show B ≤ B + 2 + 2*i ∧ B + 2 + 2*i < B + 2*bits + 1
      omega
    · exact Or.inr (Or.inr (Or.inr hp))

/-! ## §5  The row — `condAdd` from its three callees -/

/-- **`condAdd` FROM THE CHAIN.**  The `condAdd` block holds for `caPM ⨾ adder ⨾ caPM`; the proof
    cites `prepMasked_correct` (twice) and `adder_correct_via_chain` (which cites
    `majChain_correct` and `umaChainRev_correct`) and NOTHING about the adder's arithmetic. -/
theorem condAdd_from_chain (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hCb : C < 2^bits) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple shCondAddReq shDefs F c dim
      (Com.useq (caPM dim B C FL bits)
        (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
          (caPM dim B C FL bits))) := by
  refine specTriple_of_cellStep (wpre := caAssumesW) (wpost := caEnsuresW)
    condAdd_assumes rfl rfl condAdd_ensures rfl rfl ?_
  rw [condAdd_binders]
  intro ju hju jf hjf
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hccx
  have hbc' : cc.lookupVar "base" = (B : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc
  have hnc' : cc.lookupVar "bits" = (bits : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hcc' : cc.lookupVar "cst" = (C : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hcc
  have hfc' : cc.lookupVar "flag" = (FL : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc
  have huc' : cc.lookupVar "u" = ((ju : Nat) : ℂ) := by
    rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar]
  have hfvc' : cc.lookupVar "f" = ((jf : Nat) : ℂ) := by rw [hccx]; rfl
  have hjuN : ju < 2^bits := by
    rw [valN_toN (valN_pow shDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hnc))] at hju
    exact hju
  have hjf2 : jf < 2 := by
    simpa [valN_toN (evalF_lit_any shDefs F (c.withVar "u" ((ju : Nat) : ℂ)) 2)] using hjf
  have hfCb : jf * C < 2^bits := by
    interval_cases jf
    · simp
    · simpa using hCb
  show (∀ p ∈ writerCells shDefs F cc caAssumesW, p.1 < dim)
    ∧ Consistent (writerCells shDefs F cc caAssumesW)
    ∧ CellStep dim _ (writerCells shDefs F cc caAssumesW) (writerCells shDefs F cc caEnsuresW)
  rw [ca_assumes_cells F cc B bits FL ju jf hbc' hnc' hfc' huc' hfvc',
      ca_ensures_cells F cc B bits FL C ju jf hbc' hnc' hcc' hfc' huc' hfvc']
  refine ⟨caCells_dim B bits FL ju 0 _ dim hdim hfd, caCells_consistent B bits FL ju 0 _ hFLout, ?_⟩
  -- step 1: `prepMasked` loads `f·cst` into the even band (`0 ⊕ x = x`)
  have h1 := pm_link F cc dim bits B C FL 0 ju jf hbc' hnc' hcc' hfc' hFLout hdim hfd
    (Nat.two_pow_pos bits) hjf2 (jf*C)
    (fun i hi => by rw [testBit_xorNN 0 (jf*C) bits i hi, Nat.zero_testBit, Bool.false_xor])
  -- step 2: `adder` — the odd band becomes `(u + f·cst) mod 2^bits`
  have h2 := adder_link F cc dim bits B FL (jf*C) ju (Nat.testBit jf 0) hbc' hFLout hdim hfd
    hfCb hjuN ((ju + jf*C) % 2^bits) (fun i hi => by rw [Nat.add_comm ju (jf*C)])
  -- step 3: `prepMasked` again clears the even band (`x ⊕ x = 0`)
  have h3 := pm_link F cc dim bits B C FL (jf*C) ((ju + jf*C) % 2^bits) jf
    hbc' hnc' hcc' hfc' hFLout hdim hfd hfCb hjf2 0
    (fun i hi => by rw [testBit_xorNN (jf*C) (jf*C) bits i hi, Bool.xor_self, Nat.zero_testBit])
  exact CellStep.seq h1 (CellStep.seq h2 h3)

/-- **THE TWO HALVES MEET** for `condAdd`: the row holds for the command the corpus's own
    lowering produces. `G` (the elaboration fuel) and `F` (the spec fuel) are independent. -/
theorem condAdd_meets_its_spec (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hCb : C < 2^bits) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+11) env
            (Circ.call "condAdd"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCondAddReq shDefs F c dim Cm := by
  rw [condAdd_lower_G] at hC2
  cases hC2
  exact condAdd_from_chain F c dim bits B C FL hnc hbc hcc hfc hCb hFLout hdim hfd

/-- ANTI-VACUITY at a real setting, with `hC` taken from the corpus's own lowering.
    `bits = 2`, `base = 0`, `cst = 3`, `flag = 5`: the control is ABOVE the block `[0, 5)`, so
    `hFLout` is DISCHARGED rather than assumed, and `cst = 3 < 4 = 2^bits`. -/
theorem condAdd_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((3 : Nat) : ℂ)) (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shCondAddReq shDefs F c 6
      (Com.useq (caPM 6 0 3 5 2)
        (Com.useq (gateCom 6 (cuccaro_n_bit_adder_full 2 0)) (caPM 6 0 3 5 2))) :=
  condAdd_meets_its_spec F c 6 2 0 3 5 hnc hbc hcc hfc (by norm_num) (Or.inr (by omega))
    (by omega) (by omega) 0 [] [] _ (condAdd_lower_G 6 2 0 3 5 0 [] [])

/-! ## §6  gates -/

#verify_clean FormalRV.QParamSpec.CorpusShor.mem_caCells
#verify_clean FormalRV.QParamSpec.CorpusShor.mem_pmCells
#verify_clean FormalRV.QParamSpec.CorpusShor.mem_adCells
#verify_clean FormalRV.QParamSpec.CorpusShor.caCells_dim
#verify_clean FormalRV.QParamSpec.CorpusShor.pmCells_dim
#verify_clean FormalRV.QParamSpec.CorpusShor.adCells_dim
#verify_clean FormalRV.QParamSpec.CorpusShor.caCells_consistent
#verify_clean FormalRV.QParamSpec.CorpusShor.pmCells_consistent
#verify_clean FormalRV.QParamSpec.CorpusShor.adCells_consistent
#verify_clean FormalRV.QParamSpec.CorpusShor.pmAssumesW_is_pinned
#verify_clean FormalRV.QParamSpec.CorpusShor.pmEnsuresW_is_pinned
#verify_clean FormalRV.QParamSpec.CorpusShor.adAssumesW_is_pinned
#verify_clean FormalRV.QParamSpec.CorpusShor.adEnsuresW_is_pinned
#verify_clean FormalRV.QParamSpec.CorpusShor.ca_assumes_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.ca_ensures_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.pm_assumes_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.pm_ensures_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.ad_assumes_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.ad_ensures_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.caPM_pair
#verify_clean FormalRV.QParamSpec.CorpusShor.pm_link
#verify_clean FormalRV.QParamSpec.CorpusShor.adder_link
#verify_clean FormalRV.QParamSpec.CorpusShor.condAdd_from_chain
#verify_clean FormalRV.QParamSpec.CorpusShor.condAdd_meets_its_spec
#verify_clean FormalRV.QParamSpec.CorpusShor.condAdd_row_is_satisfiable

end FormalRV.QParamSpec.CorpusShor
