/-
  FormalRV.Audit.CainXu2026.Semantic.ChainInPlace —
  ★★★★★★★★ **CX-2: `qclaInPlace` FROM ITS EIGHT CALLEES' PARSED ROWS.**

  ── WHAT THIS IS ─────────────────────────────────────────────────────────────
  `qclaInPlace_correct` (`QclaCarry` §47) proves the block by `specTriple_of_basis_relabel` over
  the WHOLE `inPlaceGate` — it re-derives, in one encoding equality, what Draper's in-place adder
  does to a basis state.  It cites NOTHING about the `qclaInitG`, `qclaInitP`, `qclaCarry`,
  `qclaSumIn`, `qclaNotB` or `qclaComputeInv` rows: rewrite any of those six `spec` blocks in the
  artifact and that theorem still goes through.

  This file proves the SAME `(block, circuit)` obligation — `qclaInPlace_from_chain`, whose
  statement is `qclaInPlace_correct`'s, hypothesis for hypothesis — from

    • `qclaInitG_correct`   (stage 1),      • `qclaInitP_correct`  (stages 2 and 6),
    • `qclaCarry_correct`   (stage 3),      • `qclaSumIn_correct`  (stage 4),
    • `qclaNotB_correct`    (stages 5, 8),
    • `qclaComputeInv_correct_via_chain`    (stage 7 — CX-1's CHAINED twin, never the legacy row),
    • `CellStep.ofRow` eight times under `CellStep.seq` seven times,

  and nothing else about the circuit.

  ── THE SHAPE ────────────────────────────────────────────────────────────────
  Write `s := (u+v) % 2^n`, `G := ipG n u v = andN(n−1, u, v)`, `W := carryWord(n−1,u,v)` and
  `¬s := ipW n s` (the sum with its low `n−1` bits complemented).  The nine boundaries are

     A=u  P=v   Z=0     X=0
      1 ─qclaInitG(n−1)─────▶  Z = 2·G
      2 ─qclaInitP(n)───────▶  P = u ⊕ v
      3 ─qclaCarry(n−1)─────▶  Z = W
      4 ─qclaSumIn(n−1)─────▶  P = s              ⭐ THE ANSWER IS ALREADY HERE
      5 ─qclaNotB(n−1)──────▶  P = ¬s
      6 ─qclaInitP(n−2)─────▶  P = ipQ n u s
      7 ─qclaComputeInv(n−1)▶  Z = 0,  P = ¬s     ⭐ CITES CX-1
      8 ─qclaNotB(n−1)──────▶  P = s

  Stages 5–8 exist only to clear `qz`, and must do it WITHOUT `v` — stage 4 overwrote it.  That
  works because THE CARRY CANNOT TELL `v` FROM `¬s` (`carryAtB_congr_of_compl_sum`, Draper's
  trick), spent exactly once here, in `ip_carry_swap`.

  ── WHERE CX-2 DIFFERS FROM CX-1 ─────────────────────────────────────────────
  ⚠ THE `qz` WORD IS MASKED AT WIDTH `n−1` TWICE OVER.  Stage 1 runs at width `n−1`, so wire
  `qz + n` is never written and CX-1's word `2 · cmpG u v` is WRONG here (its bit `n` is
  `u_{n−1} ∧ v_{n−1}`).  `2 · ipG n u v` is right because `ipG < 2^(n−1)`.  Likewise the carry
  word is `bitWord (carryAtB u v) n`, not `… (n+1)`.  Getting either wrong shows up as an
  unprovable `hpostF` at the `qz + n` wire, NOT where the mistake is.

  ── THE LOWERING ─────────────────────────────────────────────────────────────
  DEGENERATE, as in CX-3: the row is already stated on the `Gate` TREE and `gateCom` sends
  `.seq g h ↦ Com.useq (gateCom g) (gateCom h)` DEFINITIONALLY, so the eight statements are split
  by a bare `show`.  `qclaInPlace_from_chain` and `qclaInPlace_correct_via_chain` are therefore
  statement-identical and the twin is a bare application.

  Verify:  `lake env lean -M 8000 --tstack 60000
             FormalRV/Audit/CainXu2026/Semantic/ChainInPlace.lean`

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.ChainQcla

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

/-! ## §1  THE CALLER'S `ensures`, AS CELLS

`cmpPre_cells` (CX-1) already decodes the caller's `assumes` — `qclaInPlace` shares it with
`qclaCompute` byte for byte.  Only the `ensures` is new, and it is fuel-polymorphic: `(u+v)%2^n`
has no `.app`. -/

theorem ipPost_cells (Fc : Nat) (cc : Ctx) (n qa qb st qz qx u v : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ)) (hqx : cc.lookupVar "qx" = ((qx : ℕ) : ℂ))
    (hu : cc.lookupVar "u" = ((u : ℕ) : ℂ)) (hv : cc.lookupVar "v" = ((v : ℕ) : ℂ)) :
    writerCells cxDefs Fc cc ipPost
      = ciCells n qa qb st qz qx u ((u + v) % 2 ^ n) (fun _ => false) := by
  have hsum : toN (SExpr.evalF cxDefs Fc cc
      (SExpr.mod ((SExpr.var "u").add (.var "v")) ((SExpr.lit 2).pow (.var "n"))))
      = (u + v) % 2 ^ n :=
    valN_toN (valN_mod _ _ _ _ _ (u + v) (2 ^ n)
      (valN_add _ _ _ _ _ u v (valN_var _ _ _ _ _ hu) (valN_var _ _ _ _ _ hv))
      (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
      (Nat.two_pow_pos n))
  show writerCells cxDefs Fc cc
    (.tensor (.tensor (.tensor (.ketE (.var "u") qcABand)
        (.ketE (SExpr.mod ((SExpr.var "u").add (.var "v")) ((SExpr.lit 2).pow (.var "n")))
          qcPBand))
      (.ketConst false qcZBand)) (.ketConst false qcXBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qa st n u
        (ci_wires_A _ cc qa st n hst hqa hs hn) (valN_toN (valN_var _ _ _ _ _ hu)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qb st n _ (ci_wires_P _ cc qb st n hst hqb hs hn) hsum,
    cellsEq_ketConst_stride cxDefs _ cc false _ qz 1 (n + 1) (ci_wires_Z _ cc qz n hqz hn),
    cellsEq_ketConst_stride cxDefs _ cc false _ qx 1 n (ci_wires_X _ cc qx n hqx hn)]
  rfl

/-! ## §2  THE TWO NEW CALLEE BLOCKS — `qclaSumIn` and `qclaNotB`

CX-1 named `qclaInitP`'s and `qclaInitG`'s writers; these two are the blocks CX-2 adds to the
chain's closure.  Each pin is `rfl` against the parse. -/

/-- ⚠ WIDTH `n`, NOT `qcZBand`'s `n + 1`: `qclaSumIn` reads the carry band ONE WIRE NARROWER. -/
def siZBand : Band := .range .q (.var "qz") ((SExpr.var "qz").add (.var "n"))

/-- ⚠ `z` FIRST — the `.prog` tensor order is `|z⟩ ⊗ |v⟩`, and `writerCells` concatenates. -/
def siAssumesW : Writer :=
  .tensor (.ketE (.var "z") siZBand) (.ketE (.var "v") qcPBand)

def siEnsuresW : Writer :=
  .tensor (.ketE (.var "z") siZBand)
    (.ketE (SExpr.app "xorN" [.var "n", .var "v", .var "z"]) qcPBand)

theorem si_binders : cxSumInReq.binders
    = [("v", some ((SExpr.lit 2).pow (.var "n"))),
       ("z", some ((SExpr.lit 2).pow (.var "n")))] := rfl

theorem si_assumes : cxSumInReq.assumes = some { ket := .w siAssumesW } := rfl

theorem si_ensures : cxSumInReq.ensures = some { ket := .w siEnsuresW } := rfl

def nbAssumesW : Writer := .ketE (.var "v") qcPBand

def nbEnsuresW : Writer :=
  .ketE (SExpr.app "xorN"
    [.var "n", .var "v", ((SExpr.lit 2).pow (.var "n")).sub (.lit 1)]) qcPBand

theorem nb_binders : cxNotBReq.binders
    = [("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl

theorem nb_assumes : cxNotBReq.assumes = some { ket := .w nbAssumesW } := rfl

theorem nb_ensures : cxNotBReq.ensures = some { ket := .w nbEnsuresW } := rfl

theorem si_wires_Z (Fc : Nat) (cc : Ctx) (qz n : Nat)
    (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ)) (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) :
    Band.wires cxDefs Fc cc siZBand = strideWires qz 1 n := by
  show Band.wires cxDefs Fc cc (.range .q (.var "qz") ((SExpr.var "qz").add (.var "n"))) = _
  rw [wires_range_q cxDefs Fc cc _ _ qz (qz + n) (valN_var _ _ _ _ _ hqz)
        (valN_add _ _ _ _ _ qz n (valN_var _ _ _ _ _ hqz) (valN_var _ _ _ _ _ hn)),
    show qz + n - qz = n from by omega]

/-- `qclaSumIn`'s two bands: the carry band FIRST. -/
def siCells (m qb st qz vv zv : Nat) : List (Nat × Bool) :=
  (List.range m).map (fun j => (qz + 1 * j, Nat.testBit zv j))
    ++ (List.range m).map (fun i => (qb + st * i, Nat.testBit vv i))

theorem mem_siCells (m qb st qz vv zv : Nat) (p : Nat × Bool) :
    p ∈ siCells m qb st qz vv zv ↔
      (∃ j, j < m ∧ (qz + 1 * j, Nat.testBit zv j) = p)
      ∨ (∃ i, i < m ∧ (qb + st * i, Nat.testBit vv i) = p) := by
  simp only [siCells, List.mem_append, List.mem_map, List.mem_range]

theorem siCells_dim (m qb st qz vv zv dim : Nat) (hst : 0 < st)
    (hdb : qb + st * m ≤ dim) (hdz : qz + m ≤ dim) :
    ∀ p ∈ siCells m qb st qz vv zv, p.1 < dim := by
  intro p hp
  rw [mem_siCells] at hp
  rcases hp with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
  · change qz + 1 * j < dim; omega
  · have : st * i < st * m := (Nat.mul_lt_mul_left hst).mpr hi
    change qb + st * i < dim; omega

theorem siCells_consistent (m qb st qz vv zv : Nat) (hst : 0 < st)
    (hdisj : ∀ i, i < m → ∀ j, j < m → qb + st * i ≠ qz + j) :
    Consistent (siCells m qb st qz vv zv) := by
  intro p hp q hq hpq
  rw [mem_siCells] at hp hq
  rcases hp with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ <;>
  rcases hq with ⟨j', hj', rfl⟩ | ⟨i', hi', rfl⟩ <;>
    change _ = _ at hpq <;> change _ = _
  · exact congrArg (Nat.testBit zv) (by omega)
  · exact absurd (show qb + st * i' = qz + j from by omega) (hdisj i' hi' j hj)
  · exact absurd (show qb + st * i = qz + j' from by omega) (hdisj i hi j' hj')
  · exact congrArg (Nat.testBit vv) (Nat.eq_of_mul_eq_mul_left hst (by omega))

def siWin (m qb st qz : Nat) (q : Nat) : Prop :=
  (∃ j, j < m ∧ q = qz + j) ∨ (∃ i, i < m ∧ q = qb + st * i)

theorem siCells_wire (m qb st qz vv zv : Nat) (q : Nat) :
    (∃ p ∈ siCells m qb st qz vv zv, p.1 = q) ↔ siWin m qb st qz q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_siCells] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨j, hj, by change qz + 1 * j = qz + j; omega⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨_, (mem_siCells m qb st qz vv zv _).2 (Or.inl ⟨j, hj, rfl⟩), by
        change qz + 1 * j = qz + j; omega⟩
    · exact ⟨_, (mem_siCells m qb st qz vv zv _).2 (Or.inr ⟨i, hi, rfl⟩), rfl⟩

theorem siAssumes_cells (Fc : Nat) (cc : Ctx) (m qb st qz vv zv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((m : ℕ) : ℂ)) (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ)) (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hv : cc.lookupVar "v" = ((vv : ℕ) : ℂ)) (hz : cc.lookupVar "z" = ((zv : ℕ) : ℂ)) :
    writerCells cxDefs Fc cc siAssumesW = siCells m qb st qz vv zv := by
  show writerCells cxDefs Fc cc
    (.tensor (.ketE (.var "z") siZBand) (.ketE (.var "v") qcPBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qz 1 m zv
        (si_wires_Z _ cc qz m hqz hn) (valN_toN (valN_var _ _ _ _ _ hz)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qb st m vv
        (ci_wires_P _ cc qb st m hst hqb hs hn) (valN_toN (valN_var _ _ _ _ _ hv))]
  rfl

theorem siEnsures_cells (Fc : Nat) (cc : Ctx) (m qb st qz vv zv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((m : ℕ) : ℂ)) (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ)) (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hv : cc.lookupVar "v" = ((vv : ℕ) : ℂ)) (hz : cc.lookupVar "z" = ((zv : ℕ) : ℂ)) :
    writerCells cxDefs (Fc + (m + 1)) cc siEnsuresW
      = siCells m qb st qz (xorNN m vv zv) zv := by
  have hxor : toN (SExpr.evalF cxDefs (Fc + (m + 1)) cc
      (SExpr.app "xorN" [.var "n", .var "v", .var "z"])) = xorNN m vv zv :=
    valN_toN (xorN_value_at cxDefs cx_xorN_lookup cx_bit_lookup vv zv m Fc cc _ _ _
      (valN_var _ _ _ _ _ hn) (valN_var _ _ _ _ _ hv) (valN_var _ _ _ _ _ hz))
  show writerCells cxDefs (Fc + (m + 1)) cc
    (.tensor (.ketE (.var "z") siZBand)
      (.ketE (SExpr.app "xorN" [.var "n", .var "v", .var "z"]) qcPBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qz 1 m zv
        (si_wires_Z _ cc qz m hqz hn) (valN_toN (valN_var _ _ _ _ _ hz)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qb st m _ (ci_wires_P _ cc qb st m hst hqb hs hn) hxor]
  rfl

/-- `qclaNotB`'s single band. -/
def nbCells (m qb st vv : Nat) : List (Nat × Bool) :=
  (List.range m).map (fun i => (qb + st * i, Nat.testBit vv i))

theorem mem_nbCells (m qb st vv : Nat) (p : Nat × Bool) :
    p ∈ nbCells m qb st vv ↔ (∃ i, i < m ∧ (qb + st * i, Nat.testBit vv i) = p) := by
  simp only [nbCells, List.mem_map, List.mem_range]

theorem nbCells_dim (m qb st vv dim : Nat) (hst : 0 < st) (hdb : qb + st * m ≤ dim) :
    ∀ p ∈ nbCells m qb st vv, p.1 < dim := by
  intro p hp
  rw [mem_nbCells] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have : st * i < st * m := (Nat.mul_lt_mul_left hst).mpr hi
  change qb + st * i < dim; omega

theorem nbCells_consistent (m qb st vv : Nat) (hst : 0 < st) :
    Consistent (nbCells m qb st vv) := by
  intro p hp q hq hpq
  rw [mem_nbCells] at hp hq
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨i', hi', rfl⟩ := hq
  change _ = _ at hpq
  change _ = _
  exact congrArg (Nat.testBit vv) (Nat.eq_of_mul_eq_mul_left hst (by omega))

def nbWin (m qb st : Nat) (q : Nat) : Prop := ∃ i, i < m ∧ q = qb + st * i

theorem nbCells_wire (m qb st vv : Nat) (q : Nat) :
    (∃ p ∈ nbCells m qb st vv, p.1 = q) ↔ nbWin m qb st q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_nbCells] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, (mem_nbCells m qb st vv _).2 ⟨i, hi, rfl⟩, rfl⟩

theorem nbAssumes_cells (Fc : Nat) (cc : Ctx) (m qb st vv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((m : ℕ) : ℂ)) (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ)) (hv : cc.lookupVar "v" = ((vv : ℕ) : ℂ)) :
    writerCells cxDefs Fc cc nbAssumesW = nbCells m qb st vv := by
  show writerCells cxDefs Fc cc (.ketE (.var "v") qcPBand) = _
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qb st m vv
        (ci_wires_P _ cc qb st m hst hqb hs hn) (valN_toN (valN_var _ _ _ _ _ hv))]
  rfl

theorem nbEnsures_cells (Fc : Nat) (cc : Ctx) (m qb st vv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((m : ℕ) : ℂ)) (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ)) (hv : cc.lookupVar "v" = ((vv : ℕ) : ℂ)) :
    writerCells cxDefs (Fc + (m + 1)) cc nbEnsuresW
      = nbCells m qb st (xorNN m vv (2 ^ m - 1)) := by
  have hxor : toN (SExpr.evalF cxDefs (Fc + (m + 1)) cc
      (SExpr.app "xorN"
        [.var "n", .var "v", ((SExpr.lit 2).pow (.var "n")).sub (.lit 1)]))
      = xorNN m vv (2 ^ m - 1) :=
    valN_toN (xorN_value_at cxDefs cx_xorN_lookup cx_bit_lookup vv (2 ^ m - 1) m Fc cc _ _ _
      (valN_var _ _ _ _ _ hn) (valN_var _ _ _ _ _ hv)
      (valN_sub _ _ _ _ _ (2 ^ m) 1
        (valN_pow _ _ _ _ _ 2 m (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
        (valN_lit _ _ _ _) (Nat.one_le_two_pow)))
  show writerCells cxDefs (Fc + (m + 1)) cc
    (.ketE (SExpr.app "xorN"
      [.var "n", .var "v", ((SExpr.lit 2).pow (.var "n")).sub (.lit 1)]) qcPBand) = _
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qb st m _
        (ci_wires_P _ cc qb st m hst hqb hs hn) hxor]
  rfl

/-! ## §3  THE CALLER'S FOUR BANDS, AS A WINDOW

`CellStep.ofRow` fixes the window to "the wires of `Lpre`"; stage 7's `Lpre` is a `ciCells` and
`computeInvGate_local` is stated at `cmpWin`, so the two must be identified.  CX-1 never needed
this — its three callees are all narrower than the caller. -/

theorem ciCells_wire (m qa qb st qz qx av pv : Nat) (zb : Nat → Bool) (q : Nat) :
    (∃ p ∈ ciCells m qa qb st qz qx av pv zb, p.1 = q) ↔ cmpWin m qa qb st qz qx q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ciCells] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact cmpWin_qa m qa qb st qz qx i hi
    · exact cmpWin_qb m qa qb st qz qx i hi
    · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, by change qz + 1 * j = qz + j; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, by change qx + 1 * w = qx + w; omega⟩))
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨_, (mem_ciCells m qa qb st qz qx av pv zb _).2 (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨_, (mem_ciCells m qa qb st qz qx av pv zb _).2
        (Or.inr (Or.inl ⟨i, hi, rfl⟩)), rfl⟩
    · exact ⟨_, (mem_ciCells m qa qb st qz qx av pv zb _).2
        (Or.inr (Or.inr (Or.inl ⟨j, by omega, rfl⟩))), by change qz + 1 * j = qz + j; omega⟩
    · exact ⟨_, (mem_ciCells m qa qb st qz qx av pv zb _).2
        (Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))), by change qx + 1 * w = qx + w; omega⟩


/-! ## §4  THE BIT ARITHMETIC — the joins between the nine boundaries

Each lemma below is the reason one stage's `ensures` is the next stage's `assumes`, or the reason
a wire the stage does not touch already holds the right bit.  ⚠ Every word here is masked at
width `n − 1`; that is what distinguishes CX-2 from CX-1 and it is not cosmetic. -/

/-- the low-`k` mask is invisible below bit `k` — spent at EVERY stage's `hpre`. -/
theorem mask_lo (a k i : Nat) (hi : i < k) : Nat.testBit (a % 2 ^ k) i = Nat.testBit a i := by
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

/-- ★ the generate word stage 1 writes: `andN(n−1, ·, ·)` at the MASKED operands the callee sees.
    ⚠ NOT `cmpG u v` — that word's bit `n − 1` is nonzero and wire `qz + n` would not ride. -/
def ipG (n u v : Nat) : Nat := andNN (n - 1) (u % 2 ^ (n - 1)) (v % 2 ^ (n - 1))

theorem ipG_lt (n u v : Nat) : ipG n u v < 2 ^ (n - 1) := andNN_lt _ _ _

theorem testBit_ipG (n u v i : Nat) (hi : i < n - 1) :
    Nat.testBit (ipG n u v) i = (Nat.testBit u i && Nat.testBit v i) := by
  rw [ipG, testBit_andNN _ _ (n - 1) i hi, mask_lo u (n - 1) i hi, mask_lo v (n - 1) i hi]

/-- ★ stage 1's `hM`: the callee writes `0 ⊕ G` where the caller's post names `G`. -/
theorem initG_writes (m gv k : Nat) (hk : k < m) :
    Nat.testBit (xorNN m 0 gv) k = Nat.testBit gv k := by
  rw [testBit_xorNN _ _ m k hk]
  cases Nat.testBit gv k <;> simp

/-- ★ WIRE `qz + n` RIDES ACROSS STAGE 3: its value there is `(2·G)_n`, and `G < 2^(n−1)`. -/
theorem testBit_two_mul_hi (g m j : Nat) (hg : g < 2 ^ m) (hj : m + 1 ≤ j) :
    Nat.testBit (2 * g) j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 2 * g < 2 ^ (m + 1))
    (Nat.pow_le_pow_right (by omega) hj))

/-- stage 3's `qb`-band `hpre`: the callee reads the xor at width `n − 1`, the caller wrote it at
    width `n`, and below bit `n − 1` they agree. -/
theorem xorNN_narrow (n u v i : Nat) (hi : i < n - 1) :
    Nat.testBit (xorNN (n - 1) u v) i = Nat.testBit (xorNN n u v) i := by
  rw [testBit_xorNN _ _ (n - 1) i hi, testBit_xorNN _ _ n i (by omega)]

/-! ### §4a  the wrapped sum -/

theorem ip_sbit (n u v i : Nat) (hi : i < n) :
    Nat.testBit ((u + v) % 2 ^ n) i
      = xor (xor (carryAtB u v i) (Nat.testBit u i)) (Nat.testBit v i) := by
  rw [Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  exact testBit_add_eq_carry_xor u v i

/-- ⭐ WIRE `qb` RIDES ACROSS STAGE 4 — `qclaSumIn` is called at base `qb + st`, so bit 0 of the
    `qb` band is not a target, and it already holds `s₀` because `carryAtB u v 0 = false`.
    Drop this and stage 4's `hpostF` fails.  (The exact twin of CX-1's `cmpP_bit_zero`.) -/
theorem ip_sbit_zero (n u v : Nat) (h0n : 0 < n) :
    Nat.testBit ((u + v) % 2 ^ n) 0 = Nat.testBit (xorNN n u v) 0 := by
  rw [ip_sbit n u v 0 h0n, testBit_xorNN _ _ n 0 h0n]
  simp only [carryAtB_zero, Bool.false_xor]

/-! ### §4b  the complemented word `¬s` -/

theorem testBit_ipW_lo (n s k : Nat) (hk : k < n - 1) :
    Nat.testBit (ipW n s) k = !(Nat.testBit s k) := by
  rw [testBit_ipW]
  simp only [hk, decide_true]
  cases Nat.testBit s k <;> rfl

/-- ⭐ WIRE `qb + st·(n−1)` RIDES ACROSS STAGES 5 AND 8: `ipW` stops at `n − 1`. -/
theorem testBit_ipW_hi (n s : Nat) :
    Nat.testBit (ipW n s) (n - 1) = Nat.testBit s (n - 1) := by
  rw [testBit_ipW]
  simp only [show ¬ (n - 1 < n - 1) from by omega, decide_false, Bool.xor_false]

/-- `qclaNotB`'s `ensures` word, joined to `ipW`. -/
theorem notB_flip (m s k : Nat) (hk : k < m) :
    Nat.testBit (xorNN m (s % 2 ^ m) (2 ^ m - 1)) k = !(Nat.testBit s k) := by
  rw [testBit_xorNN _ _ m k hk, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  simp only [hk, decide_true, Bool.true_and]
  cases Nat.testBit s k <;> rfl

/-! ### §4c  stage 6's word -/

/-- the `qb` band between stages 6 and 7: `¬s` with `u`'s bits `1 … n−2` xored in.  ⚠ the `u` is
    both CLEARED at bit 0 and MASKED at `n − 1`, which is exactly why those two wires ride. -/
def ipQ (n u s : Nat) : Nat := ipW n s ^^^ ((u - u % 2) % 2 ^ (n - 1))

theorem testBit_ipQ_lo (n u s i : Nat) (h1 : 1 ≤ i) (h2 : i < n - 1) :
    Nat.testBit (ipQ n u s) i = xor (Nat.testBit (ipW n s) i) (Nat.testBit u i) := by
  rw [ipQ, Nat.testBit_xor, Nat.testBit_mod_two_pow]
  simp only [h2, decide_true, Bool.true_and, testBit_clear_low u i h1]

theorem testBit_ipQ_zero (n u s : Nat) :
    Nat.testBit (ipQ n u s) 0 = Nat.testBit (ipW n s) 0 := by
  rw [ipQ, Nat.testBit_xor, Nat.testBit_mod_two_pow, testBit_clear_low_zero]
  simp

theorem testBit_ipQ_hi (n u s : Nat) :
    Nat.testBit (ipQ n u s) (n - 1) = Nat.testBit (ipW n s) (n - 1) := by
  rw [ipQ, Nat.testBit_xor, Nat.testBit_mod_two_pow]
  simp only [show ¬ (n - 1 < n - 1) from by omega, decide_false, Bool.false_and, Bool.xor_false]

/-! ### §4d  the carry joins — stage 3, stage 4, stage 7 -/

/-- ★★ stage 3's ONE arithmetic contribution.  ⚠ the BOUNDED form of `cPG_eq_carryAtB_below` is
    what CX-2 needs: at width `n − 1` the unbounded statement is FALSE. -/
theorem ip_cPG_join (n u v : Nat) :
    ∀ k, k ≤ n - 1 → cPG (xorNN (n - 1) u v) (ipG n u v) k = carryAtB u v k :=
  cPG_eq_carryAtB_below u v _ _ (n - 1)
    (fun i hi => testBit_ipG n u v i hi)
    (fun i _ hi => testBit_xorNN _ _ (n - 1) i hi)

/-- stage 3's `hM` at the `qz` band, in the decoder's own spelling `(n−1)+1`. -/
theorem ip_carry_word_join (n u v j : Nat) (h1n : 1 ≤ n) (hj : j ≤ n - 1) :
    Nat.testBit (bitWord (carryAtB u v) n) j
      = Nat.testBit (bitWord (cPG (xorNN (n - 1) u v) (ipG n u v)) ((n - 1) + 1)) j := by
  rw [testBit_bitWord (carryAtB u v) n j (by omega),
    testBit_bitWord (cPG (xorNN (n - 1) u v) (ipG n u v)) ((n - 1) + 1) j (by omega),
    ip_cPG_join n u v j hj]

/-- ★★ stage 4's join: the `qb` band goes from `u ⊕ v` to the true sum, one carry bit at a time. -/
theorem ip_sum_join (n u v i : Nat) (hi : i < n - 1) :
    Nat.testBit (xorNN (n - 1) (xorNN n u v / 2) (bitWord (carryAtB u v) n / 2)) i
      = Nat.testBit ((u + v) % 2 ^ n) (i + 1) := by
  rw [testBit_xorNN _ _ (n - 1) i hi, testBit_div_two, testBit_div_two,
    testBit_xorNN _ _ n (i + 1) (by omega),
    testBit_bitWord (carryAtB u v) n (i + 1) (by omega),
    ip_sbit n u v (i + 1) (by omega)]
  cases carryAtB u v (i + 1) <;> cases Nat.testBit u (i + 1) <;>
    cases Nat.testBit v (i + 1) <;> rfl

/-- ★★★★★★ **DRAPER'S TRICK, SPENT ONCE.**  The carry tree cannot tell `v` from `¬s`: stage 7
    reads the `qz` band the caller already has, even though `v` is long gone. -/
theorem ip_carry_swap (n u v : Nat) :
    ∀ j, j ≤ n - 1 →
      carryAtB (u % 2 ^ (n - 1)) (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1)) j = carryAtB u v j := by
  intro j hj
  rw [carryAtB_congr_below u (ipW n ((u + v) % 2 ^ n))
      (u % 2 ^ (n - 1)) (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1)) (n - 1)
      (fun i hi => mask_lo u (n - 1) i hi)
      (fun i hi => mask_lo (ipW n ((u + v) % 2 ^ n)) (n - 1) i hi) j hj]
  exact carryAtB_congr_of_compl_sum u v (ipW n ((u + v) % 2 ^ n)) (n - 1)
    (fun i hi => by rw [testBit_ipW_lo n _ i hi, ip_sbit n u v i (by omega)]) j hj

/-- stage 7's `qz`-band `hpre`, in the decoder's own spelling. -/
theorem ip_carry_word_stage7 (n u v j : Nat) (h1n : 1 ≤ n) (hj : j ≤ n - 1) :
    Nat.testBit (bitWord (carryAtB (u % 2 ^ (n - 1))
        (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1))) ((n - 1) + 1)) j
      = Nat.testBit (bitWord (carryAtB u v) n) j := by
  rw [testBit_bitWord _ ((n - 1) + 1) j (by omega), testBit_bitWord _ n j (by omega),
    ip_carry_swap n u v j hj]

/-- ★★ stage 7's `qb`-band `hpre`: `qclaComputeInv`'s `assumes` names `cmpP` of the masked
    operands, and that IS `ipQ`.  ⚠ `Bool.xor_comm` is load-bearing on the `1 ≤ i` side. -/
theorem stage7_qb_join (n u s i : Nat) (hi : i < n - 1) :
    Nat.testBit (cmpP (n - 1) (u % 2 ^ (n - 1)) (ipW n s % 2 ^ (n - 1))) i
      = Nat.testBit (ipQ n u s) i := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [cmpP_bit_zero (n - 1) _ _ (by omega), mask_lo (ipW n s) (n - 1) 0 hi,
      testBit_ipQ_zero]
  · rw [testBit_cmpP (n - 1) _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.mod_lt _ (Nat.two_pow_pos _)) i hipos,
      mask_lo u (n - 1) i hi, mask_lo (ipW n s) (n - 1) i hi,
      testBit_ipQ_lo n u s i hipos hi]
    cases Nat.testBit u i <;> cases Nat.testBit (ipW n s) i <;> rfl


/-! ## §5  THE EIGHT LINKS — one `CellStep.ofRow` per statement

Each link takes its OWN `F` and swallows its callee's fuel arithmetic internally; the untouched
coordinates are PARAMETERS (`zb` for the `qz` band wherever the stage does not touch it), which is
what makes the seven middles unify at `CellStep.seq`. -/

/-- ★★★★★ **LINK 1 — `qclaInitG`'s ROW, AT WIDTH `n − 1`.**  It writes `2·G` into
`q[qz+1, qz+n)`.

⚠ WIRE `qz` AND WIRE `qz + n` ARE BOTH OUTSIDE THE CALL'S BAND, and the caller's post needs `0` on
both: `2·G` is even (`testBit_two_mul_zero`) and `G < 2^(n−1)` (`testBit_two_mul_hi`).  The second
is the CX-2-only obligation — CX-1's stage ran at full width and had no such wire. -/
theorem ip_initG_link (F : Nat) (cc : Ctx) (dim n qa qb st qz qx u v : Nat)
    (hst : 0 < st) (h1n : 1 < n)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : cc.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : Nat) : ℂ)) (hs : cc.lookupVar "st" = ((st : Nat) : ℂ))
    (hqz : cc.lookupVar "qz" = ((qz : Nat) : ℂ)) :
    CellStep dim (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 (n - 1)))
      (ciCells n qa qb st qz qx u v (fun _ => false))
      (ciCells n qa qb st qz qx u v (fun j => Nat.testBit (2 * ipG n u v) j)) := by
  have hmul : st * (n - 1) ≤ st * n := Nat.mul_le_mul (Nat.le_refl st) (by omega)
  have h0d : 0 < dim := by omega
  -- the narrowed separations, in the callee's own shape
  have hab' : ∀ i, i < n - 1 → ∀ j, j < n - 1 → qa + st * i ≠ qb + st * j :=
    fun i hi j hj => hab i (by omega) j (by omega)
  have haz' : ∀ i, i < n - 1 → ∀ j, j < n - 1 → qa + st * i ≠ qz + j + 1 :=
    fun i hi j hj => by have := haz i (by omega) (j + 1) (by omega); omega
  have hbz' : ∀ i, i < n - 1 → ∀ j, j < n - 1 → qb + st * i ≠ qz + j + 1 :=
    fun i hi j hj => by have := hbz i (by omega) (j + 1) (by omega); omega
  have haz'' : ∀ i, i < n - 1 → ∀ j, j ≤ n - 1 → qa + st * i ≠ qz + j :=
    fun i hi j hj => haz i (by omega) j (by omega)
  have hbz'' : ∀ i, i < n - 1 → ∀ j, j ≤ n - 1 → qb + st * i ≠ qz + j :=
    fun i hi j hj => hbz i (by omega) j (by omega)
  have hwtG : Gate.WellTyped dim (ccxLevel qa st qb st (qz + 1) 1 (n - 1)) := by
    refine ccxLevel_wellTyped dim qa st qb st (qz + 1) 1 h0d (n - 1) (fun k hk => ?_)
    have h1 : st * k < st * n := (Nat.mul_lt_mul_left hst).mpr (by omega)
    exact ⟨by omega, by omega, by omega, hab k (by omega) k (by omega),
      by have := haz k (by omega) (k + 1) (by omega); omega,
      by have := hbz k (by omega) (k + 1) (by omega); omega⟩
  have hpairG : IsPairChannel dim (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 (n - 1)))
      (Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 (n - 1))) :=
    IsPairChannel.gateCom dim _ hwtG
  -- the callee's parameter context: only `n` changes
  set ccG0 : Ctx := cc.withVar "n" (((n - 1 : Nat)) : ℂ) with hccG0
  have hn0 : ccG0.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccG0]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqa0 : ccG0.lookupVar "qa" = ((qa : Nat) : ℂ) := by
    rw [hccG0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqa
  have hqb0 : ccG0.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hccG0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb
  have hs0 : ccG0.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccG0]; simpa [Ctx.withVar, Ctx.lookupVar] using hs
  have hqz0 : ccG0.lookupVar "qz" = ((qz : Nat) : ℂ) := by
    rw [hccG0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqz
  have hrowG := qclaInitG_correct F dim (n - 1) qa qb st qz ccG0 hn0 hqa0 hqb0 hs0 hqz0 hst
    hab' haz' hbz' (by omega) (by omega) (by omega)
  have hfold : (List.range (n - 1)).foldl (fun acc k => Com.useq acc
      (Com.embedU (BaseUCom.CCX (qa + st * k) (qb + st * k) (qz + k + 1)))) Com.cskip
      = gateCom dim (ccxLevel qa st qb st (qz + 1) 1 (n - 1)) := by
    rw [gateCom_ccxLevel_eq_foldl dim qa st qb st (qz + 1) 1 (n - 1)]
    simp only [show ∀ k : Nat, qz + 1 + 1 * k = qz + k + 1 from fun k => by omega]
  rw [hfold] at hrowG
  have hm := specTriple_meets (wpre := igAssumesW) (wpost := igEnsuresW)
    ig_assumes rfl rfl ig_ensures rfl rfl hpairG hrowG
  rw [ig_binders] at hm
  have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = (((n - 1 : Nat)) : ℂ) → ∀ x : Nat,
      x < 2 ^ (n - 1) →
      x < toN (SExpr.evalF cxDefs ((F + 1) + ((n - 1) + 1)) c' ((SExpr.lit 2).pow (.var "n"))) := by
    intro c' hc' x hx
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (n - 1) (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
    exact hx
  have hnU : (ccG0.withVar "u" (((u % 2 ^ (n - 1) : Nat)) : ℂ)).lookupVar "n"
      = (((n - 1 : Nat)) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hnUV : ((ccG0.withVar "u" (((u % 2 ^ (n - 1) : Nat)) : ℂ)).withVar "v"
      (((v % 2 ^ (n - 1) : Nat)) : ℂ)).lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hm2 := hm (u % 2 ^ (n - 1)) (hbnd ccG0 hn0 _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
    (v % 2 ^ (n - 1)) (hbnd _ hnU _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
    0 (hbnd _ hnUV 0 (Nat.two_pow_pos _))
  set ccG : Ctx := ((ccG0.withVar "u" (((u % 2 ^ (n - 1) : Nat)) : ℂ)).withVar "v"
    (((v % 2 ^ (n - 1) : Nat)) : ℂ)).withVar "z" (((0 : Nat)) : ℂ) with hccG
  have hn1 : ccG.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccG]; simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hqa1 : ccG.lookupVar "qa" = ((qa : Nat) : ℂ) := by
    rw [hccG]; simpa [Ctx.withVar, Ctx.lookupVar] using hqa0
  have hqb1 : ccG.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hccG]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb0
  have hs1 : ccG.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccG]; simpa [Ctx.withVar, Ctx.lookupVar] using hs0
  have hqz1 : ccG.lookupVar "qz" = ((qz : Nat) : ℂ) := by
    rw [hccG]; simpa [Ctx.withVar, Ctx.lookupVar] using hqz0
  have hu1 : ccG.lookupVar "u" = (((u % 2 ^ (n - 1) : Nat)) : ℂ) := by
    rw [hccG]; simp [Ctx.withVar, Ctx.lookupVar]
  have hv1 : ccG.lookupVar "v" = (((v % 2 ^ (n - 1) : Nat)) : ℂ) := by
    rw [hccG]; simp [Ctx.withVar, Ctx.lookupVar]
  have hz1 : ccG.lookupVar "z" = (((0 : Nat)) : ℂ) := by rw [hccG]; rfl
  have hA := igAssumes_cells ((F + 1) + ((n - 1) + 1)) ccG (n - 1) qa qb st qz
    (u % 2 ^ (n - 1)) (v % 2 ^ (n - 1)) 0 hst hn1 hqa1 hqb1 hs1 hqz1 hu1 hv1 hz1
  have hE := igEnsures_cells F ccG (n - 1) qa qb st qz
    (u % 2 ^ (n - 1)) (v % 2 ^ (n - 1)) 0 hst hn1 hqa1 hqb1 hs1 hqz1 hu1 hv1 hz1
  have hm3 : (∀ p ∈ writerCells cxDefs ((F + 1) + ((n - 1) + 1)) ccG igEnsuresW, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs ((F + 1) + ((n - 1) + 1)) ccG igEnsuresW,
        Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 (n - 1))
          (basisOf cxDefs ((F + 1) + ((n - 1) + 1)) ccG igAssumesW (fun _ => false)) p.1
            = p.2 := hm2
  rw [hE] at hm3
  have hMc : ∀ p ∈ igCells (n - 1) qa qb st qz (u % 2 ^ (n - 1)) (v % 2 ^ (n - 1))
        (xorNN (n - 1) 0 (ipG n u v)),
      Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 (n - 1))
        (basisOf cxDefs ((F + 1) + ((n - 1) + 1)) ccG igAssumesW (fun _ => false)) p.1 = p.2 :=
    hm3 (igCells_dim (n - 1) qa qb st qz _ _ _ dim hst (by omega) (by omega) (by omega))
  have hg0 : ∀ p ∈ igCells (n - 1) qa qb st qz (u % 2 ^ (n - 1)) (v % 2 ^ (n - 1)) 0,
      basisOf cxDefs ((F + 1) + ((n - 1) + 1)) ccG igAssumesW (fun _ => false) p.1 = p.2 := by
    rw [← hA]
    exact basisOf_meets cxDefs ((F + 1) + ((n - 1) + 1)) ccG igAssumesW rfl
      (by rw [hA]
          exact igCells_consistent (n - 1) qa qb st qz _ _ _ hst hab'
            (fun i hi j hj ↦ by have := haz'' i hi (j + 1) (by omega); omega)
            (fun i hi j hj ↦ by have := hbz'' i hi (j + 1) (by omega); omega)) _
  refine CellStep.ofRow (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 (n - 1))) _ hpairG _ _
    (igCells (n - 1) qa qb st qz (u % 2 ^ (n - 1)) (v % 2 ^ (n - 1)) 0)
    (igCells (n - 1) qa qb st qz (u % 2 ^ (n - 1)) (v % 2 ^ (n - 1))
      (xorNN (n - 1) 0 (ipG n u v)))
    (basisOf cxDefs ((F + 1) + ((n - 1) + 1)) ccG igAssumesW (fun _ => false))
    (WindowLocal.mono
      (WindowLocal.ofGIn (initGWin (n - 1) qa qb st qz) _
        (gIn_ccxLevel (initGWin (n - 1) qa qb st qz) qa st qb st (qz + 1) 1 (n - 1)
          (fun k hk => ⟨Or.inl ⟨k, hk, rfl⟩, Or.inr (Or.inl ⟨k, hk, rfl⟩),
            Or.inr (Or.inr ⟨k, hk, by omega⟩)⟩)))
      (fun q hq => (igCells_wire (n - 1) qa qb st qz _ _ _ q).mpr hq))
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    ?_ hg0 hMc ?_ ?_
  · intro p hp
    rw [mem_igCells] at hp
    rw [mem_ciCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · exact Or.inl ⟨i, by omega, by rw [mask_lo u (n - 1) i hi]⟩
    · exact Or.inr (Or.inl ⟨i, by omega, by rw [mask_lo v (n - 1) i hi]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k + 1, by omega, by
        rw [show qz + 1 * (k + 1) = qz + 1 + 1 * k from by omega]
        simp [Nat.zero_testBit]⟩))
  · intro p hp hwin
    rw [mem_ciCells] at hp
    rw [mem_igCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · rcases (igCells_wire (n - 1) qa qb st qz _ _ _ (qa + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩ | ⟨k, hk, he⟩
      · have hii : i = i' := Nat.eq_of_mul_eq_mul_left hst (by omega)
        subst hii
        exact Or.inl ⟨i, hi', by rw [mask_lo u (n - 1) i hi']⟩
      · exact absurd he (hab i hi i' (by omega))
      · exact absurd (show qa + st * i = qz + (k + 1) from by omega) (haz i hi (k + 1) (by omega))
    · rcases (igCells_wire (n - 1) qa qb st qz _ _ _ (qb + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩ | ⟨k, hk, he⟩
      · exact absurd he.symm (hab i' (by omega) i hi)
      · have hii : i = i' := Nat.eq_of_mul_eq_mul_left hst (by omega)
        subst hii
        exact Or.inr (Or.inl ⟨i, hi', by rw [mask_lo v (n - 1) i hi']⟩)
      · exact absurd (show qb + st * i = qz + (k + 1) from by omega) (hbz i hi (k + 1) (by omega))
    · rcases (igCells_wire (n - 1) qa qb st qz _ _ _ (qz + 1 * j)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩ | ⟨k, hk, he⟩
      · exact absurd (show qa + st * i' = qz + j from by omega) (haz i' (by omega) j (by omega))
      · exact absurd (show qb + st * i' = qz + j from by omega) (hbz i' (by omega) j (by omega))
      · have hjk : j = k + 1 := by omega
        subst hjk
        exact Or.inr (Or.inr ⟨k, hk, by
          rw [show qz + 1 * (k + 1) = qz + 1 + 1 * k from by omega, testBit_two_mul_succ,
            initG_writes (n - 1) (ipG n u v) k hk]⟩)
    · exfalso
      rcases (igCells_wire (n - 1) qa qb st qz _ _ _ (qx + 1 * w)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩ | ⟨k, hk, he⟩
      · exact hax i' (by omega) w hw (by omega)
      · exact hbx i' (by omega) w hw (by omega)
      · exact hzx w hw (k + 1) (by omega) (by omega)
  · intro p hp hnw
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by rw [testBit_two_mul_zero]⟩))
      · by_cases hjn : j < n
        · exact absurd ((igCells_wire (n - 1) qa qb st qz _ _ _ _).mpr
            (Or.inr (Or.inr ⟨j - 1, by omega, by omega⟩))) hnw
        · exact Or.inr (Or.inr (Or.inl ⟨j, hj, by
            rw [testBit_two_mul_hi (ipG n u v) (n - 1) j (ipG_lt n u v) (by omega)]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))

/-- ★★★★★ **LINK 2 — `qclaInitP`'s ROW, AT FULL WIDTH.**  Called at `(n, qa, qb, st)`, it XORs
the whole `qa` band into the `qb` band: `v ↦ u ⊕ v`.

★ This is the ONE stage that rebinds no gadget parameter at all, so its callee context is the
caller's; and the `qz`/`qx` bands ride as the opaque family `zb`. -/
theorem ip_initP_full_link (F : Nat) (cc : Ctx) (dim n qa qb st qz qx u v : Nat)
    (zb : Nat → Bool) (hst : 0 < st) (h0n : 0 < n)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hn : cc.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : Nat) : ℂ)) (hs : cc.lookupVar "st" = ((st : Nat) : ℂ)) :
    CellStep dim (gateCom dim (cxLevel qa st qb st n))
      (ciCells n qa qb st qz qx u v zb)
      (ciCells n qa qb st qz qx u (xorNN n u v) zb) := by
  have h0d : 0 < dim := by omega
  have hwtP : Gate.WellTyped dim (cxLevel qa st qb st n) := by
    refine cxLevel_wellTyped dim qa st qb st h0d n (fun k hk => ?_)
    have h1 : st * k < st * n := (Nat.mul_lt_mul_left hst).mpr hk
    exact ⟨by omega, by omega, hab k hk k hk⟩
  have hpairP : IsPairChannel dim (gateCom dim (cxLevel qa st qb st n))
      (Gate.applyNat (cxLevel qa st qb st n)) := IsPairChannel.gateCom dim _ hwtP
  have hrowP := qclaInitP_correct F dim n qa qb st cc hn hqa hqb hs hst hab had hbd
  rw [(gateCom_cxLevel_eq_foldl dim qa st qb st n).symm] at hrowP
  have hm := specTriple_meets (wpre := initPAssumesW) (wpost := initPEnsuresW)
    initP_assumes rfl rfl initP_ensures rfl rfl hpairP hrowP
  rw [initP_binders] at hm
  have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = ((n : Nat) : ℂ) → ∀ x : Nat, x < 2 ^ n →
      x < toN (SExpr.evalF cxDefs (F + (n + 1)) c' ((SExpr.lit 2).pow (.var "n"))) := by
    intro c' hc' x hx
    rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
    exact hx
  have hnU : (cc.withVar "u" ((u : Nat) : ℂ)).lookupVar "n" = ((n : Nat) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hm2 := hm u (hbnd cc hn u hu) v (hbnd _ hnU v hv)
  set ccP : Ctx := (cc.withVar "u" ((u : Nat) : ℂ)).withVar "v" ((v : Nat) : ℂ) with hccP
  have hn1 : ccP.lookupVar "n" = ((n : Nat) : ℂ) := by
    rw [hccP]; simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hqa1 : ccP.lookupVar "qa" = ((qa : Nat) : ℂ) := by
    rw [hccP]; simpa [Ctx.withVar, Ctx.lookupVar] using hqa
  have hqb1 : ccP.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hccP]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb
  have hs1 : ccP.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccP]; simpa [Ctx.withVar, Ctx.lookupVar] using hs
  have hu1 : ccP.lookupVar "u" = ((u : Nat) : ℂ) := by
    rw [hccP]; simp [Ctx.withVar, Ctx.lookupVar]
  have hv1 : ccP.lookupVar "v" = ((v : Nat) : ℂ) := by rw [hccP]; rfl
  have hA := initPAssumes_cells (F + (n + 1)) ccP n qa qb st u v hst hn1 hqa1 hqb1 hs1 hu1 hv1
  have hE := initPEnsures_cells F ccP n qa qb st u v hst hn1 hqa1 hqb1 hs1 hu1 hv1
  have hm3 : (∀ p ∈ writerCells cxDefs (F + (n + 1)) ccP initPEnsuresW, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs (F + (n + 1)) ccP initPEnsuresW,
        Gate.applyNat (cxLevel qa st qb st n)
          (basisOf cxDefs (F + (n + 1)) ccP initPAssumesW (fun _ => false)) p.1 = p.2 := hm2
  rw [hE] at hm3
  have hMc := hm3 (initPCells_dim n qa qb st u _ dim hst had hbd)
  have hg0 : ∀ p ∈ initPCells n qa qb st u v,
      basisOf cxDefs (F + (n + 1)) ccP initPAssumesW (fun _ => false) p.1 = p.2 := by
    rw [← hA]
    exact basisOf_meets cxDefs (F + (n + 1)) ccP initPAssumesW rfl
      (by rw [hA]; exact initPCells_consistent n qa qb st u v hst hab) _
  refine CellStep.ofRow (gateCom dim (cxLevel qa st qb st n)) _ hpairP _ _
    (initPCells n qa qb st u v)
    (initPCells n qa qb st u (xorNN n u v))
    (basisOf cxDefs (F + (n + 1)) ccP initPAssumesW (fun _ => false))
    (WindowLocal.mono
      (WindowLocal.ofGIn (initPWin n qa qb st) _
        (gIn_cxLevel (initPWin n qa qb st) qa st qb st n
          (fun k hk => ⟨Or.inl ⟨k, hk, rfl⟩, Or.inr ⟨k, hk, rfl⟩⟩)))
      (fun q hq => (initPCells_wire n qa qb st _ _ q).mpr hq))
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    ?_ hg0 hMc ?_ ?_
  · intro p hp
    rw [mem_initPCells] at hp
    rw [mem_ciCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · intro p hp hwin
    rw [mem_ciCells] at hp
    rw [mem_initPCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
    · exfalso
      rcases (initPCells_wire n qa qb st _ _ (qz + 1 * j)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · exact haz i' hi' j (by omega) (by omega)
      · exact hbz i' hi' j (by omega) (by omega)
    · exfalso
      rcases (initPCells_wire n qa qb st _ _ (qx + 1 * w)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · exact hax i' hi' w hw (by omega)
      · exact hbx i' hi' w hw (by omega)
  · intro p hp hnw
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact absurd ((initPCells_wire n qa qb st _ _ _).mpr (Or.inl ⟨i, hi, rfl⟩)) hnw
    · exact absurd ((initPCells_wire n qa qb st _ _ _).mpr (Or.inr ⟨i, hi, rfl⟩)) hnw
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))


/-- ★★★★★ **LINK 5 AND LINK 8 — `qclaNotB`'s ROW, ONE THEOREM APPLIED TWICE.**  Both stages are
the SAME gate `xLevel qb st (n−1)`; only the `qb`-band words differ, so the word change is stated
as two hypotheses and the link is proved once.

⚠ WIRE `qb + st·(n−1)` IS OUTSIDE THE CALL, so `hhi` — "the top bit is unchanged" — is what makes
`hpostF` go through.  For both instances it is `testBit_ipW_hi`. -/
theorem ip_notB_link (F : Nat) (cc : Ctx) (dim n qa qb st qz qx av bv bw : Nat)
    (zb : Nat → Bool) (hst : 0 < st) (h1n : 1 < n)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hflip : ∀ i, i < n - 1 → Nat.testBit bw i = !(Nat.testBit bv i))
    (htop : Nat.testBit bw (n - 1) = Nat.testBit bv (n - 1))
    (hn : cc.lookupVar "n" = ((n : Nat) : ℂ)) (hqb : cc.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hs : cc.lookupVar "st" = ((st : Nat) : ℂ)) :
    CellStep dim (gateCom dim (xLevel qb st (n - 1)))
      (ciCells n qa qb st qz qx av bv zb)
      (ciCells n qa qb st qz qx av bw zb) := by
  have hmul : st * (n - 1) ≤ st * n := Nat.mul_le_mul (Nat.le_refl st) (by omega)
  have h0d : 0 < dim := by omega
  have hwtN : Gate.WellTyped dim (xLevel qb st (n - 1)) := by
    refine xLevel_wellTyped dim qb st h0d (n - 1) (fun k hk => ?_)
    have h1 : st * k < st * n := (Nat.mul_lt_mul_left hst).mpr (by omega)
    omega
  have hpairN : IsPairChannel dim (gateCom dim (xLevel qb st (n - 1)))
      (Gate.applyNat (xLevel qb st (n - 1))) := IsPairChannel.gateCom dim _ hwtN
  set ccN0 : Ctx := cc.withVar "n" (((n - 1 : Nat)) : ℂ) with hccN0
  have hn0 : ccN0.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccN0]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqb0 : ccN0.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hccN0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb
  have hs0 : ccN0.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccN0]; simpa [Ctx.withVar, Ctx.lookupVar] using hs
  have hrowN := qclaNotB_correct F dim (n - 1) qb st ccN0 hn0 hqb0 hs0 hst (by omega)
  rw [(gateCom_xLevel_eq_foldl dim qb st (n - 1)).symm] at hrowN
  have hm := specTriple_meets (wpre := nbAssumesW) (wpost := nbEnsuresW)
    nb_assumes rfl rfl nb_ensures rfl rfl hpairN hrowN
  rw [nb_binders] at hm
  have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = (((n - 1 : Nat)) : ℂ) → ∀ x : Nat,
      x < 2 ^ (n - 1) →
      x < toN (SExpr.evalF cxDefs (F + ((n - 1) + 1)) c' ((SExpr.lit 2).pow (.var "n"))) := by
    intro c' hc' x hx
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (n - 1) (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
    exact hx
  have hm2 := hm (bv % 2 ^ (n - 1)) (hbnd ccN0 hn0 _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
  set ccN : Ctx := ccN0.withVar "v" (((bv % 2 ^ (n - 1) : Nat)) : ℂ) with hccN
  have hn1 : ccN.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccN]; simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hqb1 : ccN.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hccN]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb0
  have hs1 : ccN.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccN]; simpa [Ctx.withVar, Ctx.lookupVar] using hs0
  have hv1 : ccN.lookupVar "v" = (((bv % 2 ^ (n - 1) : Nat)) : ℂ) := by rw [hccN]; rfl
  have hA := nbAssumes_cells (F + ((n - 1) + 1)) ccN (n - 1) qb st (bv % 2 ^ (n - 1)) hst
    hn1 hqb1 hs1 hv1
  have hE := nbEnsures_cells F ccN (n - 1) qb st (bv % 2 ^ (n - 1)) hst hn1 hqb1 hs1 hv1
  have hm3 : (∀ p ∈ writerCells cxDefs (F + ((n - 1) + 1)) ccN nbEnsuresW, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs (F + ((n - 1) + 1)) ccN nbEnsuresW,
        Gate.applyNat (xLevel qb st (n - 1))
          (basisOf cxDefs (F + ((n - 1) + 1)) ccN nbAssumesW (fun _ => false)) p.1 = p.2 := hm2
  rw [hE] at hm3
  have hMc := hm3 (nbCells_dim (n - 1) qb st _ dim hst (by omega))
  have hg0 : ∀ p ∈ nbCells (n - 1) qb st (bv % 2 ^ (n - 1)),
      basisOf cxDefs (F + ((n - 1) + 1)) ccN nbAssumesW (fun _ => false) p.1 = p.2 := by
    rw [← hA]
    exact basisOf_meets cxDefs (F + ((n - 1) + 1)) ccN nbAssumesW rfl
      (by rw [hA]; exact nbCells_consistent (n - 1) qb st _ hst) _
  refine CellStep.ofRow (gateCom dim (xLevel qb st (n - 1))) _ hpairN _ _
    (nbCells (n - 1) qb st (bv % 2 ^ (n - 1)))
    (nbCells (n - 1) qb st (xorNN (n - 1) (bv % 2 ^ (n - 1)) (2 ^ (n - 1) - 1)))
    (basisOf cxDefs (F + ((n - 1) + 1)) ccN nbAssumesW (fun _ => false))
    (WindowLocal.mono
      (WindowLocal.ofGIn (nbWin (n - 1) qb st) _
        (gIn_xLevel (nbWin (n - 1) qb st) qb st (n - 1) (fun k hk => ⟨k, hk, rfl⟩)))
      (fun q hq => (nbCells_wire (n - 1) qb st _ q).mpr hq))
    (ciCells_dim n qa qb st qz qx av _ _ dim hst had hbd hzd hxd)
    (ciCells_dim n qa qb st qz qx av _ _ dim hst had hbd hzd hxd)
    ?_ hg0 hMc ?_ ?_
  · intro p hp
    rw [mem_nbCells] at hp
    rw [mem_ciCells]
    obtain ⟨i, hi, rfl⟩ := hp
    exact Or.inr (Or.inl ⟨i, by omega, by rw [mask_lo bv (n - 1) i hi]⟩)
  · intro p hp hwin
    rw [mem_ciCells] at hp
    rw [mem_nbCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exfalso
      obtain ⟨i', hi', he⟩ := (nbCells_wire (n - 1) qb st _ (qa + st * i)).mp hwin
      exact hab i hi i' (by omega) he
    · obtain ⟨i', hi', he⟩ := (nbCells_wire (n - 1) qb st _ (qb + st * i)).mp hwin
      have hii : i = i' := Nat.eq_of_mul_eq_mul_left hst (by omega)
      subst hii
      exact ⟨i, hi', by rw [notB_flip (n - 1) bv i hi', hflip i hi']⟩
    · exfalso
      obtain ⟨i', hi', he⟩ := (nbCells_wire (n - 1) qb st _ (qz + 1 * j)).mp hwin
      exact hbz i' (by omega) j (by omega) (by omega)
    · exfalso
      obtain ⟨i', hi', he⟩ := (nbCells_wire (n - 1) qb st _ (qx + 1 * w)).mp hwin
      exact hbx i' (by omega) w hw (by omega)
  · intro p hp hnw
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · by_cases hin : i < n - 1
      · exact absurd ((nbCells_wire (n - 1) qb st _ _).mpr ⟨i, hin, rfl⟩) hnw
      · have hie : i = n - 1 := by omega
        subst hie
        exact Or.inr (Or.inl ⟨n - 1, hi, by rw [htop]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))

/-- stage 6's join: `qclaInitP` at base `+st` and width `n−2` XORs `u`'s bits `1 … n−2` into the
`qb` band, which is exactly what `ipQ` records.  ⚠ `Bool.xor_comm` is load-bearing. -/
theorem ip_initP2_join (n u s i : Nat) (hi : i < n - 2) :
    Nat.testBit (xorNN (n - 2) ((u / 2) % 2 ^ (n - 2)) ((ipW n s / 2) % 2 ^ (n - 2))) i
      = Nat.testBit (ipQ n u s) (i + 1) := by
  rw [testBit_xorNN _ _ (n - 2) i hi, mask_lo (u / 2) (n - 2) i hi,
    mask_lo (ipW n s / 2) (n - 2) i hi, testBit_div_two, testBit_div_two,
    testBit_ipQ_lo n u s (i + 1) (by omega) (by omega)]
  cases Nat.testBit u (i + 1) <;> cases Nat.testBit (ipW n s) (i + 1) <;> rfl

/-- ★★★★★ **LINK 6 — `qclaInitP`'s ROW, SHIFTED AND AT WIDTH `n − 2`.**  Called at
`(n−2, qa+st, qb+st, st)`.

⚠ WIRES `qb` AND `qb + st·(n−1)` ARE BOTH OUTSIDE THE CALL, and the caller's post needs
`(¬s)₀` and `(¬s)_{n−1}` on them — already true, by `testBit_ipQ_zero` / `testBit_ipQ_hi`, i.e.
because the `u` this stage xors in is CLEARED at bit 0 and MASKED at `n − 1`. -/
theorem ip_initP_shift_link (F : Nat) (cc : Ctx) (dim n qa qb st qz qx u s : Nat)
    (zb : Nat → Bool) (hst : 0 < st) (h2n : 2 < n)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hsv : cc.lookupVar "st" = ((st : Nat) : ℂ)) :
    CellStep dim (gateCom dim (cxLevel (qa + st) st (qb + st) st (n - 2)))
      (ciCells n qa qb st qz qx u (ipW n s) zb)
      (ciCells n qa qb st qz qx u (ipQ n u s) zb) := by
  have hmul : ∀ k, k < n → st * k < st * n := fun k hk => (Nat.mul_lt_mul_left hst).mpr hk
  have hnn : n - 2 + 1 = n - 1 := by omega
  have hshA : qa + st + st * (n - 2) = qa + st * (n - 1) := by
    rw [shift_index_up qa st (n - 2), hnn]
  have hshB : qb + st + st * (n - 2) = qb + st * (n - 1) := by
    rw [shift_index_up qb st (n - 2), hnn]
  have hmul1 : st * (n - 1) ≤ st * n := Nat.mul_le_mul (Nat.le_refl st) (by omega)
  have h0d : 0 < dim := by omega
  have hdisjP : ∀ i, i < n - 2 → ∀ j, j < n - 2 → qa + st + st * i ≠ qb + st + st * j := by
    intro i hi j hj
    rw [shift_index_up, shift_index_up]
    exact hab (i + 1) (by omega) (j + 1) (by omega)
  have hwtP : Gate.WellTyped dim (cxLevel (qa + st) st (qb + st) st (n - 2)) := by
    refine cxLevel_wellTyped dim (qa + st) st (qb + st) st h0d (n - 2) (fun k hk => ?_)
    have h1 := hmul (k + 1) (by omega)
    refine ⟨?_, ?_, hdisjP k hk k hk⟩
    · rw [shift_index_up]; omega
    · rw [shift_index_up]; omega
  have hpairP : IsPairChannel dim (gateCom dim (cxLevel (qa + st) st (qb + st) st (n - 2)))
      (Gate.applyNat (cxLevel (qa + st) st (qb + st) st (n - 2))) :=
    IsPairChannel.gateCom dim _ hwtP
  set ccP0 : Ctx := ((cc.withVar "n" (((n - 2 : Nat)) : ℂ)).withVar "qa"
    (((qa + st : Nat)) : ℂ)).withVar "qb" (((qb + st : Nat)) : ℂ) with hccP0
  have hn0 : ccP0.lookupVar "n" = (((n - 2 : Nat)) : ℂ) := by
    rw [hccP0]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqa0 : ccP0.lookupVar "qa" = (((qa + st : Nat)) : ℂ) := by
    rw [hccP0]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqb0 : ccP0.lookupVar "qb" = (((qb + st : Nat)) : ℂ) := by rw [hccP0]; rfl
  have hs0 : ccP0.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccP0]; simpa [Ctx.withVar, Ctx.lookupVar] using hsv
  have hrowP := qclaInitP_correct F dim (n - 2) (qa + st) (qb + st) st ccP0 hn0 hqa0 hqb0 hs0
    hst hdisjP (by omega) (by omega)
  rw [(gateCom_cxLevel_eq_foldl dim (qa + st) st (qb + st) st (n - 2)).symm] at hrowP
  have hm := specTriple_meets (wpre := initPAssumesW) (wpost := initPEnsuresW)
    initP_assumes rfl rfl initP_ensures rfl rfl hpairP hrowP
  rw [initP_binders] at hm
  have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = (((n - 2 : Nat)) : ℂ) → ∀ x : Nat,
      x < 2 ^ (n - 2) →
      x < toN (SExpr.evalF cxDefs (F + ((n - 2) + 1)) c' ((SExpr.lit 2).pow (.var "n"))) := by
    intro c' hc' x hx
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (n - 2) (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
    exact hx
  have hnU : (ccP0.withVar "u" ((((u / 2) % 2 ^ (n - 2) : Nat)) : ℂ)).lookupVar "n"
      = (((n - 2 : Nat)) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hm2 := hm ((u / 2) % 2 ^ (n - 2))
    (hbnd ccP0 hn0 _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
    ((ipW n s / 2) % 2 ^ (n - 2)) (hbnd _ hnU _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
  set ccP : Ctx := (ccP0.withVar "u" ((((u / 2) % 2 ^ (n - 2) : Nat)) : ℂ)).withVar "v"
    ((((ipW n s / 2) % 2 ^ (n - 2) : Nat)) : ℂ) with hccP
  have hn1 : ccP.lookupVar "n" = (((n - 2 : Nat)) : ℂ) := by
    rw [hccP]; simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hqa1 : ccP.lookupVar "qa" = (((qa + st : Nat)) : ℂ) := by
    rw [hccP]; simpa [Ctx.withVar, Ctx.lookupVar] using hqa0
  have hqb1 : ccP.lookupVar "qb" = (((qb + st : Nat)) : ℂ) := by
    rw [hccP]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb0
  have hs1 : ccP.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccP]; simpa [Ctx.withVar, Ctx.lookupVar] using hs0
  have hu1 : ccP.lookupVar "u" = ((((u / 2) % 2 ^ (n - 2) : Nat)) : ℂ) := by
    rw [hccP]; simp [Ctx.withVar, Ctx.lookupVar]
  have hv1 : ccP.lookupVar "v" = ((((ipW n s / 2) % 2 ^ (n - 2) : Nat)) : ℂ) := by
    rw [hccP]; rfl
  have hA := initPAssumes_cells (F + ((n - 2) + 1)) ccP (n - 2) (qa + st) (qb + st) st
    ((u / 2) % 2 ^ (n - 2)) ((ipW n s / 2) % 2 ^ (n - 2)) hst hn1 hqa1 hqb1 hs1 hu1 hv1
  have hE := initPEnsures_cells F ccP (n - 2) (qa + st) (qb + st) st
    ((u / 2) % 2 ^ (n - 2)) ((ipW n s / 2) % 2 ^ (n - 2)) hst hn1 hqa1 hqb1 hs1 hu1 hv1
  have hm3 : (∀ p ∈ writerCells cxDefs (F + ((n - 2) + 1)) ccP initPEnsuresW, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs (F + ((n - 2) + 1)) ccP initPEnsuresW,
        Gate.applyNat (cxLevel (qa + st) st (qb + st) st (n - 2))
          (basisOf cxDefs (F + ((n - 2) + 1)) ccP initPAssumesW (fun _ => false)) p.1
            = p.2 := hm2
  rw [hE] at hm3
  have hMc := hm3 (initPCells_dim (n - 2) (qa + st) (qb + st) st _ _ dim hst
    (by omega) (by omega))
  have hg0 : ∀ p ∈ initPCells (n - 2) (qa + st) (qb + st) st ((u / 2) % 2 ^ (n - 2))
      ((ipW n s / 2) % 2 ^ (n - 2)),
      basisOf cxDefs (F + ((n - 2) + 1)) ccP initPAssumesW (fun _ => false) p.1 = p.2 := by
    rw [← hA]
    exact basisOf_meets cxDefs (F + ((n - 2) + 1)) ccP initPAssumesW rfl
      (by rw [hA]; exact initPCells_consistent (n - 2) (qa + st) (qb + st) st _ _ hst hdisjP) _
  refine CellStep.ofRow (gateCom dim (cxLevel (qa + st) st (qb + st) st (n - 2))) _ hpairP _ _
    (initPCells (n - 2) (qa + st) (qb + st) st ((u / 2) % 2 ^ (n - 2))
      ((ipW n s / 2) % 2 ^ (n - 2)))
    (initPCells (n - 2) (qa + st) (qb + st) st ((u / 2) % 2 ^ (n - 2))
      (xorNN (n - 2) ((u / 2) % 2 ^ (n - 2)) ((ipW n s / 2) % 2 ^ (n - 2))))
    (basisOf cxDefs (F + ((n - 2) + 1)) ccP initPAssumesW (fun _ => false))
    (WindowLocal.mono
      (WindowLocal.ofGIn (initPWin (n - 2) (qa + st) (qb + st) st) _
        (gIn_cxLevel (initPWin (n - 2) (qa + st) (qb + st) st) (qa + st) st (qb + st) st (n - 2)
          (fun k hk => ⟨Or.inl ⟨k, hk, rfl⟩, Or.inr ⟨k, hk, rfl⟩⟩)))
      (fun q hq => (initPCells_wire (n - 2) (qa + st) (qb + st) st _ _ q).mpr hq))
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    ?_ hg0 hMc ?_ ?_
  · intro p hp
    rw [mem_initPCells] at hp
    rw [mem_ciCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i + 1, by omega, by
        rw [shift_index_up, mask_lo (u / 2) (n - 2) i hi, testBit_div_two]⟩
    · exact Or.inr (Or.inl ⟨i + 1, by omega, by
        rw [shift_index_up, mask_lo (ipW n s / 2) (n - 2) i hi, testBit_div_two]⟩)
  · intro p hp hwin
    rw [mem_ciCells] at hp
    rw [mem_initPCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · rcases (initPCells_wire (n - 2) (qa + st) (qb + st) st _ _ (qa + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · have hii : i = i' + 1 := by
          refine Nat.eq_of_mul_eq_mul_left hst ?_
          have h1 := shift_index_up qa st i'
          omega
        subst hii
        exact Or.inl ⟨i', hi', by
          rw [shift_index_up, mask_lo (u / 2) (n - 2) i' hi', testBit_div_two]⟩
      · exact absurd (by rw [shift_index_up] at he; exact he)
          (hab i hi (i' + 1) (by omega))
    · rcases (initPCells_wire (n - 2) (qa + st) (qb + st) st _ _ (qb + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · exact absurd (by rw [shift_index_up] at he; exact he.symm)
          (hab (i' + 1) (by omega) i hi)
      · have hii : i = i' + 1 := by
          refine Nat.eq_of_mul_eq_mul_left hst ?_
          have h1 := shift_index_up qb st i'
          omega
        subst hii
        exact Or.inr ⟨i', hi', by
          rw [shift_index_up, ip_initP2_join n u s i' hi']⟩
    · exfalso
      rcases (initPCells_wire (n - 2) (qa + st) (qb + st) st _ _ (qz + 1 * j)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · rw [shift_index_up] at he
        exact haz (i' + 1) (by omega) j (by omega) (by omega)
      · rw [shift_index_up] at he
        exact hbz (i' + 1) (by omega) j (by omega) (by omega)
    · exfalso
      rcases (initPCells_wire (n - 2) (qa + st) (qb + st) st _ _ (qx + 1 * w)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · rw [shift_index_up] at he
        exact hax (i' + 1) (by omega) w hw (by omega)
      · rw [shift_index_up] at he
        exact hbx (i' + 1) (by omega) w hw (by omega)
  · intro p hp hnw
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact Or.inr (Or.inl ⟨0, by omega, by rw [testBit_ipQ_zero]⟩)
      · by_cases hin : i < n - 1
        · exact absurd ((initPCells_wire (n - 2) (qa + st) (qb + st) st _ _ _).mpr
            (Or.inr ⟨i - 1, by omega, shift_index_down qb st i hipos⟩)) hnw
        · have hie : i = n - 1 := by omega
          subst hie
          exact Or.inr (Or.inl ⟨n - 1, hi, by rw [testBit_ipQ_hi]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))


/-- ★★★★★ **LINK 3 — `qclaCarry`'s ROW, AT WIDTH `n − 1`.**  It replaces `2·G` on the `qz` band
by the ripple carry of `u` and `v`; the `qa` band is outside its window and RIDES
(`carryGate_local`).

⚠ The join is `ip_cPG_join` — the callee's `ensures` names `cWordPG(n−1, p, g)`, the caller's
names `carryWord(n−1, u, v)`, and at `p = xorN(n−1,u,v)`, `g = ipG n u v` they agree BELOW `n−1`.
⚠ WIRE `qz + n` is outside the call and holds `0` at both ends — `2·G` is small enough
(`testBit_two_mul_hi`) and `bitWord … n` is clear there (`testBit_bitWord_high`). -/
theorem ip_carry_link (F : Nat) (cc : Ctx) (dim n lg qa qb st qz qx u v : Nat)
    (hst : 0 < st) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : cc.lookupVar "n" = ((n : Nat) : ℂ)) (hqb : cc.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hs : cc.lookupVar "st" = ((st : Nat) : ℂ)) (hqz : cc.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqx : cc.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    CellStep dim (gateCom dim (carryGate (n - 1) (lgIn n lg) qb st qz qx))
      (ciCells n qa qb st qz qx u (xorNN n u v) (fun j => Nat.testBit (2 * ipG n u v) j))
      (ciCells n qa qb st qz qx u (xorNN n u v)
        (fun j => Nat.testBit (bitWord (carryAtB u v) n) j)) := by
  obtain ⟨hlo', hhi'⟩ := lgIn_bounds n lg h2n hlo hhi
  have hmul : st * (n - 1) ≤ st * n := Nat.mul_le_mul (Nat.le_refl st) (by omega)
  have hbz' : ∀ i, i < n - 1 → ∀ j, j ≤ n - 1 → qb + st * i ≠ qz + j :=
    fun i hi j hj => hbz i (by omega) j (by omega)
  have hbx' : ∀ i, i < n - 1 → ∀ w, w < n - 1 → qb + st * i ≠ qx + w :=
    fun i hi w hw => hbx i (by omega) w (by omega)
  have hzx' : ∀ w, w < n - 1 → ∀ j, j ≤ n - 1 → qx + w ≠ qz + j :=
    fun w hw j hj => hzx w (by omega) j (by omega)
  have hpairC : IsPairChannel dim (gateCom dim (carryGate (n - 1) (lgIn n lg) qb st qz qx))
      (Gate.applyNat (carryGate (n - 1) (lgIn n lg) qb st qz qx)) :=
    IsPairChannel.gateCom dim _
      (carryGate_wellTyped dim (n - 1) (lgIn n lg) qb st qz qx hst (by omega)
        (by omega) (by omega) (by omega) hbz' hbx' hzx')
  set ccC0 : Ctx := cc.withVar "n" (((n - 1 : Nat)) : ℂ) with hccC0
  have hn0 : ccC0.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccC0]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqb0 : ccC0.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hccC0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb
  have hs0 : ccC0.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccC0]; simpa [Ctx.withVar, Ctx.lookupVar] using hs
  have hqz0 : ccC0.lookupVar "qz" = ((qz : Nat) : ℂ) := by
    rw [hccC0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqz
  have hqx0 : ccC0.lookupVar "qx" = ((qx : Nat) : ℂ) := by
    rw [hccC0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqx
  have hrowC := qclaCarry_correct F ccC0 dim (n - 1) (lgIn n lg) qb st qz qx hst (by omega)
    hlo' hhi' (by omega) (by omega) (by omega) hbz' hbx' hzx' hn0 hqb0 hs0 hqz0 hqx0
  have hm := specTriple_meets (wpre := qcPre) (wpost := qcPost)
    qc_assumes rfl rfl qc_ensures rfl rfl hpairC hrowC
  rw [qc_binders] at hm
  have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = (((n - 1 : Nat)) : ℂ) → ∀ x : Nat,
      x < 2 ^ (n - 1) →
      x < toN (SExpr.evalF cxDefs (F + ((n - 1) + 2)) c' ((SExpr.lit 2).pow (.var "n"))) := by
    intro c' hc' x hx
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (n - 1) (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
    exact hx
  have hnP : (ccC0.withVar "p" (((xorNN (n - 1) u v : Nat)) : ℂ)).lookupVar "n"
      = (((n - 1 : Nat)) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hm2 := hm (xorNN (n - 1) u v) (hbnd ccC0 hn0 _ (xorNN_lt (n - 1) u v))
    (ipG n u v) (hbnd _ hnP _ (ipG_lt n u v))
  set ccC : Ctx := (ccC0.withVar "p" (((xorNN (n - 1) u v : Nat)) : ℂ)).withVar "g"
    (((ipG n u v : Nat)) : ℂ) with hccC
  have hn1 : ccC.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccC]; simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hqb1 : ccC.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hccC]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb0
  have hs1 : ccC.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccC]; simpa [Ctx.withVar, Ctx.lookupVar] using hs0
  have hqz1 : ccC.lookupVar "qz" = ((qz : Nat) : ℂ) := by
    rw [hccC]; simpa [Ctx.withVar, Ctx.lookupVar] using hqz0
  have hqx1 : ccC.lookupVar "qx" = ((qx : Nat) : ℂ) := by
    rw [hccC]; simpa [Ctx.withVar, Ctx.lookupVar] using hqx0
  have hp1 : ccC.lookupVar "p" = (((xorNN (n - 1) u v : Nat)) : ℂ) := by
    rw [hccC]; simp [Ctx.withVar, Ctx.lookupVar]
  have hg1 : ccC.lookupVar "g" = (((ipG n u v : Nat)) : ℂ) := by rw [hccC]; rfl
  have hA := qcPre_cells (F + ((n - 1) + 2)) ccC (n - 1) qb st qz qx (xorNN (n - 1) u v)
    (ipG n u v) hst hn1 hqb1 hs1 hqz1 hqx1 hp1 hg1
  have hE := qcPost_cells F ccC (n - 1) qb st qz qx (xorNN (n - 1) u v) (ipG n u v) hst
    hn1 hqb1 hs1 hqz1 hqx1 hp1 hg1
  have hm3 : (∀ p ∈ writerCells cxDefs (F + ((n - 1) + 2)) ccC qcPost, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs (F + ((n - 1) + 2)) ccC qcPost,
        Gate.applyNat (carryGate (n - 1) (lgIn n lg) qb st qz qx)
          (basisOf cxDefs (F + ((n - 1) + 2)) ccC qcPre (fun _ => false)) p.1 = p.2 := hm2
  rw [hE] at hm3
  have hMc := hm3 (qcCells_dim (n - 1) qb st qz qx _ _ dim hst (by omega) (by omega) (by omega))
  have hg0 : ∀ p ∈ qcCells (n - 1) qb st qz qx (xorNN (n - 1) u v)
      (fun j => Nat.testBit (2 * ipG n u v) j),
      basisOf cxDefs (F + ((n - 1) + 2)) ccC qcPre (fun _ => false) p.1 = p.2 := by
    rw [← hA]
    exact basisOf_meets cxDefs (F + ((n - 1) + 2)) ccC qcPre rfl
      (by rw [hA]; exact qcCells_consistent (n - 1) qb st qz qx _ _ hst hbz' hbx' hzx') _
  refine CellStep.ofRow (gateCom dim (carryGate (n - 1) (lgIn n lg) qb st qz qx)) _ hpairC _ _
    (qcCells (n - 1) qb st qz qx (xorNN (n - 1) u v)
      (fun j => Nat.testBit (2 * ipG n u v) j))
    (qcCells (n - 1) qb st qz qx (xorNN (n - 1) u v)
      (fun j => Nat.testBit
        (bitWord (cPG (xorNN (n - 1) u v) (ipG n u v)) ((n - 1) + 1)) j))
    (basisOf cxDefs (F + ((n - 1) + 2)) ccC qcPre (fun _ => false))
    (WindowLocal.mono (carryGate_local (n - 1) (lgIn n lg) qb st qz qx)
      (fun q hq => (qcCells_wire (n - 1) qb st qz qx _ _ q).mpr hq))
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    ?_ hg0 hMc ?_ ?_
  · intro p hp
    rw [mem_qcCells] at hp
    rw [mem_ciCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inr (Or.inl ⟨i, by omega, by rw [xorNN_narrow n u v i hi]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, by omega, rfl⟩))
  · intro p hp hwin
    rw [mem_ciCells] at hp
    rw [mem_qcCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exfalso
      rcases (qcCells_wire (n - 1) qb st qz qx _ _ (qa + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨j', hj', he⟩ | ⟨w', hw', he⟩
      · exact hab i hi i' (by omega) he
      · exact haz i hi j' (by omega) he
      · exact hax i hi w' (by omega) he
    · rcases (qcCells_wire (n - 1) qb st qz qx _ _ (qb + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨j', hj', he⟩ | ⟨w', hw', he⟩
      · have hii : i = i' := Nat.eq_of_mul_eq_mul_left hst (by omega)
        subst hii
        exact Or.inl ⟨i, hi', by rw [xorNN_narrow n u v i hi']⟩
      · exact absurd he (hbz i hi j' (by omega))
      · exact absurd he (hbx i hi w' (by omega))
    · rcases (qcCells_wire (n - 1) qb st qz qx _ _ (qz + 1 * j)).mp hwin with
        ⟨i', hi', he⟩ | ⟨j', hj', he⟩ | ⟨w', hw', he⟩
      · exact absurd (show qb + st * i' = qz + j from by omega) (hbz i' (by omega) j (by omega))
      · exact Or.inr (Or.inl ⟨j, by omega, by
          rw [ip_carry_word_join n u v j (by omega) (by omega)]⟩)
      · exact absurd (show qx + w' = qz + j from by omega) (hzx w' (by omega) j (by omega))
    · rcases (qcCells_wire (n - 1) qb st qz qx _ _ (qx + 1 * w)).mp hwin with
        ⟨i', hi', he⟩ | ⟨j', hj', he⟩ | ⟨w', hw', he⟩
      · exact absurd (show qb + st * i' = qx + w from by omega) (hbx i' (by omega) w hw)
      · exact absurd (show qx + w = qz + j' from by omega) (hzx w hw j' (by omega))
      · have hww : w = w' := by omega
        subst hww
        exact Or.inr (Or.inr ⟨w, hw', rfl⟩)
  · intro p hp hnw
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · by_cases hjn : j ≤ n - 1
      · exact absurd ((qcCells_wire (n - 1) qb st qz qx _ _ _).mpr
          (Or.inr (Or.inl ⟨j, hjn, by omega⟩))) hnw
      · -- ⚠ NOT `subst`: `hje : j = n` would eliminate `n`, the theorem's own parameter.
        have hje : j = n := by omega
        exact Or.inr (Or.inr (Or.inl ⟨j, hj, by
          rw [hje, testBit_bitWord_high (carryAtB u v) n n (by omega),
            testBit_two_mul_hi (ipG n u v) (n - 1) n (ipG_lt n u v) (by omega)]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))

/-- ★★★★★ **LINK 4 — `qclaSumIn`'s ROW.**  Called at `(n−1, qb+st, st, qz+1)`, it XORs the carry
band into the propagate band and THE ANSWER IS THERE: `P = (u + v) % 2^n`.

⚠ WIRE `qb` IS NOT IN THE CALL'S WINDOW (the call starts at `qb + st`), and the caller's post
needs `s₀` on it — already true, because `carryAtB u v 0 = false` (`ip_sbit_zero`).  Drop that
lemma and `hpostF` fails. -/
theorem ip_sumIn_link (F : Nat) (cc : Ctx) (dim n qa qb st qz qx u v : Nat)
    (hst : 0 < st) (h2n : 2 < n)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hsv : cc.lookupVar "st" = ((st : Nat) : ℂ)) :
    CellStep dim (gateCom dim (cxLevel (qz + 1) 1 (qb + st) st (n - 1)))
      (ciCells n qa qb st qz qx u (xorNN n u v)
        (fun j => Nat.testBit (bitWord (carryAtB u v) n) j))
      (ciCells n qa qb st qz qx u ((u + v) % 2 ^ n)
        (fun j => Nat.testBit (bitWord (carryAtB u v) n) j)) := by
  have hmulk : ∀ k, k < n → st * k < st * n := fun k hk => (Nat.mul_lt_mul_left hst).mpr hk
  have hnn : n - 1 + 1 = n := by omega
  have hshB : qb + st + st * (n - 1) = qb + st * n := by
    rw [shift_index_up qb st (n - 1), hnn]
  have h0d : 0 < dim := by omega
  have hpow : (2 : Nat) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = 1 + (n - 1) from by omega]
    rw [pow_add, pow_one]
  have hhalf : ∀ x : Nat, x < 2 ^ n → x / 2 < 2 ^ (n - 1) := by
    intro x hx; omega
  have hdisjS : ∀ i, i < n - 1 → ∀ j, j < n - 1 → qb + st + st * i ≠ qz + 1 + j := by
    intro i hi j hj
    have h1 := shift_index_up qb st i
    have h2 := hbz (i + 1) (by omega) (j + 1) (by omega)
    omega
  have hwtS : Gate.WellTyped dim (cxLevel (qz + 1) 1 (qb + st) st (n - 1)) := by
    refine cxLevel_wellTyped dim (qz + 1) 1 (qb + st) st h0d (n - 1) (fun k hk => ?_)
    have h1 := hmulk (k + 1) (by omega)
    have h2 := shift_index_up qb st k
    refine ⟨by omega, by omega, ?_⟩
    have h3 := hbz (k + 1) (by omega) (k + 1) (by omega)
    omega
  have hpairS : IsPairChannel dim (gateCom dim (cxLevel (qz + 1) 1 (qb + st) st (n - 1)))
      (Gate.applyNat (cxLevel (qz + 1) 1 (qb + st) st (n - 1))) :=
    IsPairChannel.gateCom dim _ hwtS
  set ccS0 : Ctx := ((cc.withVar "n" (((n - 1 : Nat)) : ℂ)).withVar "qb"
    (((qb + st : Nat)) : ℂ)).withVar "qz" (((qz + 1 : Nat)) : ℂ) with hccS0
  have hn0 : ccS0.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccS0]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqb0 : ccS0.lookupVar "qb" = (((qb + st : Nat)) : ℂ) := by
    rw [hccS0]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqz0 : ccS0.lookupVar "qz" = (((qz + 1 : Nat)) : ℂ) := by rw [hccS0]; rfl
  have hs0 : ccS0.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccS0]; simpa [Ctx.withVar, Ctx.lookupVar] using hsv
  have hrowS := qclaSumIn_correct F dim (n - 1) (qb + st) st (qz + 1) ccS0 hn0 hqb0 hs0 hqz0
    hst hdisjS (by omega) (by omega)
  have hfold : (List.range (n - 1)).foldl (fun acc k => Com.useq acc
      (Com.embedU (BaseUCom.CNOT (qz + 1 + k) (qb + st + st * k)))) Com.cskip
      = gateCom dim (cxLevel (qz + 1) 1 (qb + st) st (n - 1)) := by
    rw [gateCom_cxLevel_eq_foldl dim (qz + 1) 1 (qb + st) st (n - 1)]
    simp only [show ∀ k : Nat, qz + 1 + 1 * k = qz + 1 + k from fun k => by omega]
  rw [hfold] at hrowS
  have hm := specTriple_meets (wpre := siAssumesW) (wpost := siEnsuresW)
    si_assumes rfl rfl si_ensures rfl rfl hpairS hrowS
  rw [si_binders] at hm
  have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = (((n - 1 : Nat)) : ℂ) → ∀ x : Nat,
      x < 2 ^ (n - 1) →
      x < toN (SExpr.evalF cxDefs (F + ((n - 1) + 1)) c' ((SExpr.lit 2).pow (.var "n"))) := by
    intro c' hc' x hx
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (n - 1) (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
    exact hx
  have hnV : (ccS0.withVar "v" (((xorNN n u v / 2 : Nat)) : ℂ)).lookupVar "n"
      = (((n - 1 : Nat)) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hm2 := hm (xorNN n u v / 2) (hbnd ccS0 hn0 _ (hhalf _ (xorNN_lt n u v)))
    (bitWord (carryAtB u v) n / 2) (hbnd _ hnV _ (hhalf _ (bitWord_lt (carryAtB u v) n)))
  set ccS : Ctx := (ccS0.withVar "v" (((xorNN n u v / 2 : Nat)) : ℂ)).withVar "z"
    (((bitWord (carryAtB u v) n / 2 : Nat)) : ℂ) with hccS
  have hn1 : ccS.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccS]; simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hqb1 : ccS.lookupVar "qb" = (((qb + st : Nat)) : ℂ) := by
    rw [hccS]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb0
  have hs1 : ccS.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccS]; simpa [Ctx.withVar, Ctx.lookupVar] using hs0
  have hqz1 : ccS.lookupVar "qz" = (((qz + 1 : Nat)) : ℂ) := by
    rw [hccS]; simpa [Ctx.withVar, Ctx.lookupVar] using hqz0
  have hv1 : ccS.lookupVar "v" = (((xorNN n u v / 2 : Nat)) : ℂ) := by
    rw [hccS]; simp [Ctx.withVar, Ctx.lookupVar]
  have hz1 : ccS.lookupVar "z" = (((bitWord (carryAtB u v) n / 2 : Nat)) : ℂ) := by
    rw [hccS]; rfl
  have hA := siAssumes_cells (F + ((n - 1) + 1)) ccS (n - 1) (qb + st) st (qz + 1)
    (xorNN n u v / 2) (bitWord (carryAtB u v) n / 2) hst hn1 hqb1 hs1 hqz1 hv1 hz1
  have hE := siEnsures_cells F ccS (n - 1) (qb + st) st (qz + 1)
    (xorNN n u v / 2) (bitWord (carryAtB u v) n / 2) hst hn1 hqb1 hs1 hqz1 hv1 hz1
  have hm3 : (∀ p ∈ writerCells cxDefs (F + ((n - 1) + 1)) ccS siEnsuresW, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs (F + ((n - 1) + 1)) ccS siEnsuresW,
        Gate.applyNat (cxLevel (qz + 1) 1 (qb + st) st (n - 1))
          (basisOf cxDefs (F + ((n - 1) + 1)) ccS siAssumesW (fun _ => false)) p.1 = p.2 := hm2
  rw [hE] at hm3
  have hMc := hm3 (siCells_dim (n - 1) (qb + st) st (qz + 1) _ _ dim hst (by omega) (by omega))
  have hg0 : ∀ p ∈ siCells (n - 1) (qb + st) st (qz + 1) (xorNN n u v / 2)
      (bitWord (carryAtB u v) n / 2),
      basisOf cxDefs (F + ((n - 1) + 1)) ccS siAssumesW (fun _ => false) p.1 = p.2 := by
    rw [← hA]
    exact basisOf_meets cxDefs (F + ((n - 1) + 1)) ccS siAssumesW rfl
      (by rw [hA]
          exact siCells_consistent (n - 1) (qb + st) st (qz + 1) _ _ hst hdisjS) _
  refine CellStep.ofRow (gateCom dim (cxLevel (qz + 1) 1 (qb + st) st (n - 1))) _ hpairS _ _
    (siCells (n - 1) (qb + st) st (qz + 1) (xorNN n u v / 2)
      (bitWord (carryAtB u v) n / 2))
    (siCells (n - 1) (qb + st) st (qz + 1)
      (xorNN (n - 1) (xorNN n u v / 2) (bitWord (carryAtB u v) n / 2))
      (bitWord (carryAtB u v) n / 2))
    (basisOf cxDefs (F + ((n - 1) + 1)) ccS siAssumesW (fun _ => false))
    (WindowLocal.mono
      (WindowLocal.ofGIn (siWin (n - 1) (qb + st) st (qz + 1)) _
        (gIn_cxLevel (siWin (n - 1) (qb + st) st (qz + 1)) (qz + 1) 1 (qb + st) st (n - 1)
          (fun k hk => ⟨Or.inl ⟨k, hk, by omega⟩, Or.inr ⟨k, hk, rfl⟩⟩)))
      (fun q hq => (siCells_wire (n - 1) (qb + st) st (qz + 1) _ _ q).mpr hq))
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    ?_ hg0 hMc ?_ ?_
  · intro p hp
    rw [mem_siCells] at hp
    rw [mem_ciCells]
    rcases hp with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨j + 1, by omega, by
        rw [show qz + 1 * (j + 1) = qz + 1 + 1 * j from by omega, testBit_div_two]⟩))
    · exact Or.inr (Or.inl ⟨i + 1, by omega, by
        rw [shift_index_up, testBit_div_two]⟩)
  · intro p hp hwin
    rw [mem_ciCells] at hp
    rw [mem_siCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exfalso
      rcases (siCells_wire (n - 1) (qb + st) st (qz + 1) _ _ (qa + st * i)).mp hwin with
        ⟨j', hj', he⟩ | ⟨i', hi', he⟩
      · exact haz i hi (j' + 1) (by omega) (by omega)
      · rw [shift_index_up] at he
        exact hab i hi (i' + 1) (by omega) he
    · rcases (siCells_wire (n - 1) (qb + st) st (qz + 1) _ _ (qb + st * i)).mp hwin with
        ⟨j', hj', he⟩ | ⟨i', hi', he⟩
      · exact absurd (show qb + st * i = qz + (j' + 1) from by omega)
          (hbz i hi (j' + 1) (by omega))
      · have hii : i = i' + 1 := by
          refine Nat.eq_of_mul_eq_mul_left hst ?_
          have h1 := shift_index_up qb st i'
          omega
        subst hii
        exact Or.inr ⟨i', hi', by rw [shift_index_up, ip_sum_join n u v i' hi']⟩
    · rcases (siCells_wire (n - 1) (qb + st) st (qz + 1) _ _ (qz + 1 * j)).mp hwin with
        ⟨j', hj', he⟩ | ⟨i', hi', he⟩
      · have hjj : j = j' + 1 := by omega
        subst hjj
        exact Or.inl ⟨j', hj', by
          rw [show qz + 1 * (j' + 1) = qz + 1 + 1 * j' from by omega, testBit_div_two]⟩
      · exfalso
        rw [shift_index_up] at he
        exact hbz (i' + 1) (by omega) j (by omega) (by omega)
    · exfalso
      rcases (siCells_wire (n - 1) (qb + st) st (qz + 1) _ _ (qx + 1 * w)).mp hwin with
        ⟨j', hj', he⟩ | ⟨i', hi', he⟩
      · exact hzx w hw (j' + 1) (by omega) (by omega)
      · rw [shift_index_up] at he
        exact hbx (i' + 1) (by omega) w hw (by omega)
  · intro p hp hnw
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact Or.inr (Or.inl ⟨0, by omega, by rw [ip_sbit_zero n u v (by omega)]⟩)
      · exact absurd ((siCells_wire (n - 1) (qb + st) st (qz + 1) _ _ _).mpr
          (Or.inr ⟨i - 1, by omega, shift_index_down qb st i hipos⟩)) hnw
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))


/-- ★★★★★★ **LINK 7 — CX-1's CHAINED TWIN.**  `qclaComputeInv_correct_via_chain` at
`(n−1, lgIn n lg, qa, qb, st, qz, qx)` clears the `qz` band and puts `¬s` back on `qb`.

⭐ The legacy `qclaInPlace_correct`'s own comment says this stage "cannot be tracked band by band,
because `computeInvGate` is known only through `computeInv_cancels`, an equality of whole states".
CX-1 supplies exactly that band-level row, so this stage is tracked like the other seven — and it
is CX-1's `_via_chain` twin that is cited, never the legacy `qclaComputeInv_correct`.

⚠ The callee reads the `qz` band the caller already has, even though `v` was overwritten at stage
4: `ip_carry_swap` (Draper's trick) is what makes its `assumes` an instance of the caller's state. -/
theorem ip_computeInv_link (F : Nat) (cc : Ctx) (dim n lg qa qb st qz qx u v : Nat)
    (hst : 0 < st) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : cc.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : Nat) : ℂ)) (hs : cc.lookupVar "st" = ((st : Nat) : ℂ))
    (hqz : cc.lookupVar "qz" = ((qz : Nat) : ℂ)) (hqx : cc.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    CellStep dim (gateCom dim (computeInvGate (n - 1) (lgIn n lg) qa qb st qz qx))
      (ciCells n qa qb st qz qx u (ipQ n u ((u + v) % 2 ^ n))
        (fun j => Nat.testBit (bitWord (carryAtB u v) n) j))
      (ciCells n qa qb st qz qx u (ipW n ((u + v) % 2 ^ n)) (fun _ => false)) := by
  obtain ⟨hlo', hhi'⟩ := lgIn_bounds n lg h2n hlo hhi
  have hmul : st * (n - 1) ≤ st * n := Nat.mul_le_mul (Nat.le_refl st) (by omega)
  have hab' : ∀ i, i < n - 1 → ∀ j, j < n - 1 → qa + st * i ≠ qb + st * j :=
    fun i hi j hj => hab i (by omega) j (by omega)
  have haz' : ∀ i, i < n - 1 → ∀ j, j ≤ n - 1 → qa + st * i ≠ qz + j :=
    fun i hi j hj => haz i (by omega) j (by omega)
  have hbz' : ∀ i, i < n - 1 → ∀ j, j ≤ n - 1 → qb + st * i ≠ qz + j :=
    fun i hi j hj => hbz i (by omega) j (by omega)
  have hax' : ∀ i, i < n - 1 → ∀ w, w < n - 1 → qa + st * i ≠ qx + w :=
    fun i hi w hw => hax i (by omega) w (by omega)
  have hbx' : ∀ i, i < n - 1 → ∀ w, w < n - 1 → qb + st * i ≠ qx + w :=
    fun i hi w hw => hbx i (by omega) w (by omega)
  have hzx' : ∀ w, w < n - 1 → ∀ j, j ≤ n - 1 → qx + w ≠ qz + j :=
    fun w hw j hj => hzx w (by omega) j (by omega)
  have hpairI : IsPairChannel dim
      (gateCom dim (computeInvGate (n - 1) (lgIn n lg) qa qb st qz qx))
      (Gate.applyNat (computeInvGate (n - 1) (lgIn n lg) qa qb st qz qx)) :=
    IsPairChannel.gateCom dim _
      (computeInvGate_wellTyped dim (n - 1) (lgIn n lg) qa qb st qz qx hst (by omega)
        (by omega) (by omega) (by omega) (by omega) hab' haz' hbz' hbx' hzx')
  set ccI0 : Ctx := cc.withVar "n" (((n - 1 : Nat)) : ℂ) with hccI0
  have hn0 : ccI0.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccI0]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqa0 : ccI0.lookupVar "qa" = ((qa : Nat) : ℂ) := by
    rw [hccI0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqa
  have hqb0 : ccI0.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hccI0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb
  have hs0 : ccI0.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccI0]; simpa [Ctx.withVar, Ctx.lookupVar] using hs
  have hqz0 : ccI0.lookupVar "qz" = ((qz : Nat) : ℂ) := by
    rw [hccI0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqz
  have hqx0 : ccI0.lookupVar "qx" = ((qx : Nat) : ℂ) := by
    rw [hccI0]; simpa [Ctx.withVar, Ctx.lookupVar] using hqx
  -- ⭐ CX-1's twin, NOT the legacy `qclaComputeInv_correct`
  have hrowI := qclaComputeInv_correct_via_chain F ccI0 dim (n - 1) (lgIn n lg) qa qb st qz qx
    hst (by omega) hlo' hhi' (by omega) (by omega) (by omega) (by omega)
    hab' haz' hbz' hax' hbx' hzx' hn0 hqa0 hqb0 hs0 hqz0 hqx0
  have hm := specTriple_meets (wpre := cmpPost) (wpost := cmpPre)
    cmpInv_assumes rfl rfl cmpInv_ensures rfl rfl hpairI hrowI
  rw [cmpInv_binders, cmp_binders] at hm
  have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = (((n - 1 : Nat)) : ℂ) → ∀ x : Nat,
      x < 2 ^ (n - 1) →
      x < toN (SExpr.evalF cxDefs (F + (2 * (n - 1) + 2)) c'
        ((SExpr.lit 2).pow (.var "n"))) := by
    intro c' hc' x hx
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (n - 1) (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
    exact hx
  have hnU : (ccI0.withVar "u" (((u % 2 ^ (n - 1) : Nat)) : ℂ)).lookupVar "n"
      = (((n - 1 : Nat)) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hm2 := hm (u % 2 ^ (n - 1)) (hbnd ccI0 hn0 _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
    (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1))
    (hbnd _ hnU _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
  set ccI : Ctx := (ccI0.withVar "u" (((u % 2 ^ (n - 1) : Nat)) : ℂ)).withVar "v"
    (((ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1) : Nat)) : ℂ) with hccI
  have hn1 : ccI.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccI]; simpa [Ctx.withVar, Ctx.lookupVar] using hn0
  have hqa1 : ccI.lookupVar "qa" = ((qa : Nat) : ℂ) := by
    rw [hccI]; simpa [Ctx.withVar, Ctx.lookupVar] using hqa0
  have hqb1 : ccI.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hccI]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb0
  have hs1 : ccI.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccI]; simpa [Ctx.withVar, Ctx.lookupVar] using hs0
  have hqz1 : ccI.lookupVar "qz" = ((qz : Nat) : ℂ) := by
    rw [hccI]; simpa [Ctx.withVar, Ctx.lookupVar] using hqz0
  have hqx1 : ccI.lookupVar "qx" = ((qx : Nat) : ℂ) := by
    rw [hccI]; simpa [Ctx.withVar, Ctx.lookupVar] using hqx0
  have hu1 : ccI.lookupVar "u" = (((u % 2 ^ (n - 1) : Nat)) : ℂ) := by
    rw [hccI]; simp [Ctx.withVar, Ctx.lookupVar]
  have hv1 : ccI.lookupVar "v" = (((ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1) : Nat)) : ℂ) := by
    rw [hccI]; rfl
  have hA := cmpPost_cells F ccI (n - 1) qa qb st qz qx (u % 2 ^ (n - 1))
    (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1)) hst hn1 hqa1 hqb1 hs1 hqz1 hqx1 hu1 hv1
  have hE := cmpPre_cells (F + (2 * (n - 1) + 2)) ccI (n - 1) qa qb st qz qx
    (u % 2 ^ (n - 1)) (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1)) hst hn1 hqa1 hqb1 hs1 hqz1 hqx1
    hu1 hv1
  have hm3 : (∀ p ∈ writerCells cxDefs (F + (2 * (n - 1) + 2)) ccI cmpPre, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs (F + (2 * (n - 1) + 2)) ccI cmpPre,
        Gate.applyNat (computeInvGate (n - 1) (lgIn n lg) qa qb st qz qx)
          (basisOf cxDefs (F + (2 * (n - 1) + 2)) ccI cmpPost (fun _ => false)) p.1
            = p.2 := hm2
  rw [hE] at hm3
  have hMc := hm3 (ciCells_dim (n - 1) qa qb st qz qx _ _ _ dim hst (by omega) (by omega)
    (by omega) (by omega))
  have hg0 : ∀ p ∈ ciCells (n - 1) qa qb st qz qx (u % 2 ^ (n - 1))
      (cmpP (n - 1) (u % 2 ^ (n - 1)) (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1)))
      (fun j => Nat.testBit (bitWord (carryAtB (u % 2 ^ (n - 1))
        (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1))) ((n - 1) + 1)) j),
      basisOf cxDefs (F + (2 * (n - 1) + 2)) ccI cmpPost (fun _ => false) p.1 = p.2 := by
    rw [← hA]
    exact basisOf_meets cxDefs (F + (2 * (n - 1) + 2)) ccI cmpPost rfl
      (by rw [hA]
          exact ciCells_consistent (n - 1) qa qb st qz qx _ _ _ hst hab' haz' hbz' hax' hbx'
            hzx') _
  refine CellStep.ofRow (gateCom dim (computeInvGate (n - 1) (lgIn n lg) qa qb st qz qx)) _
    hpairI _ _
    (ciCells (n - 1) qa qb st qz qx (u % 2 ^ (n - 1))
      (cmpP (n - 1) (u % 2 ^ (n - 1)) (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1)))
      (fun j => Nat.testBit (bitWord (carryAtB (u % 2 ^ (n - 1))
        (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1))) ((n - 1) + 1)) j))
    (ciCells (n - 1) qa qb st qz qx (u % 2 ^ (n - 1))
      (ipW n ((u + v) % 2 ^ n) % 2 ^ (n - 1)) (fun _ => false))
    (basisOf cxDefs (F + (2 * (n - 1) + 2)) ccI cmpPost (fun _ => false))
    (WindowLocal.mono (computeInvGate_local (n - 1) (lgIn n lg) qa qb st qz qx)
      (fun q hq => (ciCells_wire (n - 1) qa qb st qz qx _ _ _ q).mpr hq))
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    ?_ hg0 hMc ?_ ?_
  · intro p hp
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, by omega, by rw [mask_lo u (n - 1) i hi]⟩
    · exact Or.inr (Or.inl ⟨i, by omega, by rw [stage7_qb_join n u ((u + v) % 2 ^ n) i hi]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, by
        rw [ip_carry_word_stage7 n u v j (by omega) (by omega)]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, by omega, rfl⟩))
  · intro p hp hwin
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · rcases (ciCells_wire (n - 1) qa qb st qz qx _ _ _ (qa + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩ | ⟨j', hj', he⟩ | ⟨w', hw', he⟩
      · have hii : i = i' := Nat.eq_of_mul_eq_mul_left hst (by omega)
        subst hii
        exact Or.inl ⟨i, hi', by rw [mask_lo u (n - 1) i hi']⟩
      · exact absurd he (hab i hi i' (by omega))
      · exact absurd he (haz i hi j' (by omega))
      · exact absurd he (hax i hi w' (by omega))
    · rcases (ciCells_wire (n - 1) qa qb st qz qx _ _ _ (qb + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩ | ⟨j', hj', he⟩ | ⟨w', hw', he⟩
      · exact absurd he.symm (hab i' (by omega) i hi)
      · have hii : i = i' := Nat.eq_of_mul_eq_mul_left hst (by omega)
        subst hii
        exact Or.inr (Or.inl ⟨i, hi', by
          rw [mask_lo (ipW n ((u + v) % 2 ^ n)) (n - 1) i hi']⟩)
      · exact absurd he (hbz i hi j' (by omega))
      · exact absurd he (hbx i hi w' (by omega))
    · rcases (ciCells_wire (n - 1) qa qb st qz qx _ _ _ (qz + 1 * j)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩ | ⟨j', hj', he⟩ | ⟨w', hw', he⟩
      · exact absurd (show qa + st * i' = qz + j from by omega) (haz i' (by omega) j (by omega))
      · exact absurd (show qb + st * i' = qz + j from by omega) (hbz i' (by omega) j (by omega))
      · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, rfl⟩))
      · exact absurd (show qx + w' = qz + j from by omega) (hzx w' (by omega) j (by omega))
    · rcases (ciCells_wire (n - 1) qa qb st qz qx _ _ _ (qx + 1 * w)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩ | ⟨j', hj', he⟩ | ⟨w', hw', he⟩
      · exact absurd (show qa + st * i' = qx + w from by omega) (hax i' (by omega) w hw)
      · exact absurd (show qb + st * i' = qx + w from by omega) (hbx i' (by omega) w hw)
      · exact absurd (show qx + w = qz + j' from by omega) (hzx w hw j' (by omega))
      · exact Or.inr (Or.inr (Or.inr ⟨w, by omega, rfl⟩))
  · intro p hp hnw
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · by_cases hin : i < n - 1
      · exact absurd ((ciCells_wire (n - 1) qa qb st qz qx _ _ _ _).mpr
          (Or.inr (Or.inl ⟨i, hin, rfl⟩))) hnw
      · have hie : i = n - 1 := by omega
        subst hie
        exact Or.inr (Or.inl ⟨n - 1, hi, by rw [testBit_ipQ_hi]⟩)
    · by_cases hjn : j ≤ n - 1
      · exact absurd ((ciCells_wire (n - 1) qa qb st qz qx _ _ _ _).mpr
          (Or.inr (Or.inr (Or.inl ⟨j, hjn, by omega⟩)))) hnw
      · -- ⚠ NOT `subst`: `hje : j = n` would eliminate `n`.
        have hje : j = n := by omega
        exact Or.inr (Or.inr (Or.inl ⟨j, hj, by
          rw [hje, testBit_bitWord_high (carryAtB u v) n n (by omega)]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))


/-! ## §6  ★★★★★★★★ THE ROW — `qclaInPlace` FROM ITS EIGHT CALLEES

`specTriple_of_cellStep` takes the parsed `assumes` to the parsed `ensures`; the eight links do
the work; `CellStep.seq` seven times, right-nested to match `inPlaceGate`'s own nesting, is the
whole composition.  ⚠ `gateCom dim (Gate.seq g h)` IS `Com.useq (gateCom dim g) (gateCom dim h)` —
definitionally — so the `show` below is free and no lowering lemma is needed to split the
circuit. -/

set_option maxHeartbeats 4000000 in
theorem qclaInPlace_from_chain (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (hst : 0 < st) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    specTriple cxInPlaceReq cxDefs (F + 2) c dim
      (gateCom dim (inPlaceGate n lg qa qb st qz qx)) := by
  refine specTriple_of_cellStep (wpre := cmpPre) (wpost := ipPost)
    ip_assumes rfl rfl ip_ensures rfl rfl ?_
  rw [ip_binders, cmp_binders]
  intro ju hju jv hjv
  rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))] at hju
  have hnU : (c.withVar "u" ((ju : Nat) : ℂ)).lookupVar "n" = ((n : Nat) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hnU))] at hjv
  set cc : Ctx := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hnc : cc.lookupVar "n" = ((n : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hqac : cc.lookupVar "qa" = ((qa : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hqa
  have hqbc : cc.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb
  have hsc : cc.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hstv
  have hqzc : cc.lookupVar "qz" = ((qz : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hqzv
  have hqxc : cc.lookupVar "qx" = ((qx : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hqxv
  have huc : cc.lookupVar "u" = ((ju : Nat) : ℂ) := by
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hvc : cc.lookupVar "v" = ((jv : Nat) : ℂ) := by rw [hcc]; rfl
  -- ⚠ `underBinders … [] c k` is `k c` only after the EMPTY-list arm reduces; `rw` cannot see
  --   through it.  Name the reduced goal (defeq) first.
  show (∀ p ∈ writerCells cxDefs (F + 2) cc cmpPre, p.1 < dim) ∧
    Consistent (writerCells cxDefs (F + 2) cc cmpPre) ∧
    CellStep dim (gateCom dim (inPlaceGate n lg qa qb st qz qx))
      (writerCells cxDefs (F + 2) cc cmpPre)
      (writerCells cxDefs (F + 2) cc ipPost)
  rw [cmpPre_cells (F + 2) cc n qa qb st qz qx ju jv hst hnc hqac hqbc hsc hqzc hqxc huc hvc,
    ipPost_cells (F + 2) cc n qa qb st qz qx ju jv hst hnc hqac hqbc hsc hqzc hqxc huc hvc]
  refine ⟨ciCells_dim n qa qb st qz qx ju _ _ dim hst had hbd hzd hxd,
    ciCells_consistent n qa qb st qz qx ju _ _ hst hab haz hbz hax hbx hzx, ?_⟩
  show CellStep dim (Com.useq (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 (n - 1)))
    (Com.useq (gateCom dim (cxLevel qa st qb st n))
      (Com.useq (gateCom dim (carryGate (n - 1) (lgIn n lg) qb st qz qx))
        (Com.useq (gateCom dim (cxLevel (qz + 1) 1 (qb + st) st (n - 1)))
          (Com.useq (gateCom dim (xLevel qb st (n - 1)))
            (Com.useq (gateCom dim (cxLevel (qa + st) st (qb + st) st (n - 2)))
              (Com.useq (gateCom dim (computeInvGate (n - 1) (lgIn n lg) qa qb st qz qx))
                (gateCom dim (xLevel qb st (n - 1)))))))))) _ _
  exact CellStep.seq
    (ip_initG_link F cc dim n qa qb st qz qx ju jv hst (by omega) had hbd hzd hxd
      hab haz hbz hax hbx hzx hnc hqac hqbc hsc hqzc)
    (CellStep.seq
      (ip_initP_full_link F cc dim n qa qb st qz qx ju jv _ hst (by omega) had hbd hzd hxd
        hab haz hbz hax hbx hju hjv hnc hqac hqbc hsc)
      (CellStep.seq
        (ip_carry_link F cc dim n lg qa qb st qz qx ju jv hst h2n hlo hhi had hbd hzd hxd
          hab haz hbz hax hbx hzx hnc hqbc hsc hqzc hqxc)
        (CellStep.seq
          (ip_sumIn_link F cc dim n qa qb st qz qx ju jv hst h2n had hbd hzd hxd
            hab haz hbz hax hbx hzx hsc)
          (CellStep.seq
            (ip_notB_link F cc dim n qa qb st qz qx ju ((ju + jv) % 2 ^ n)
              (ipW n ((ju + jv) % 2 ^ n)) _ hst (by omega) had hbd hzd hxd hab hbz hbx
              (fun i hi => testBit_ipW_lo n ((ju + jv) % 2 ^ n) i hi)
              (testBit_ipW_hi n ((ju + jv) % 2 ^ n)) hnc hqbc hsc)
            (CellStep.seq
              (ip_initP_shift_link F cc dim n qa qb st qz qx ju ((ju + jv) % 2 ^ n) _ hst h2n
                had hbd hzd hxd hab haz hbz hax hbx hsc)
              (CellStep.seq
                (ip_computeInv_link F cc dim n lg qa qb st qz qx ju jv hst h2n hlo hhi
                  had hbd hzd hxd hab haz hbz hax hbx hzx hnc hqac hqbc hsc hqzc hqxc)
                (ip_notB_link F cc dim n qa qb st qz qx ju (ipW n ((ju + jv) % 2 ^ n))
                  ((ju + jv) % 2 ^ n) _ hst (by omega) had hbd hzd hxd hab hbz hbx
                  (fun i hi => by
                    rw [testBit_ipW_lo n ((ju + jv) % 2 ^ n) i hi]
                    cases Nat.testBit ((ju + jv) % 2 ^ n) i <;> rfl)
                  (testBit_ipW_hi n ((ju + jv) % 2 ^ n)).symm hnc hqbc hsc)))))))

/-- ★★★★★★ **THE TWIN.**  Statement-identical to `qclaInPlace_correct` (`QclaCarry` §47),
hypothesis for hypothesis — NO extra hypothesis is needed, because the eight callees' `requires`
are all entailed by the caller's.  The lowering is degenerate (see the header), so the body is a
bare application rather than `rw [<lowering>]; exact …`. -/
theorem qclaInPlace_correct_via_chain (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (hst : 0 < st) (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hstv : c.lookupVar "st" = ((st : Nat) : ℂ))
    (hqzv : c.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqxv : c.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    specTriple cxInPlaceReq cxDefs (F + 2) c dim
      (gateCom dim (inPlaceGate n lg qa qb st qz qx)) :=
  qclaInPlace_from_chain F c dim n lg qa qb st qz qx hst h2n hlo hhi had hbd hzd hxd
    hab haz hbz hax hbx hzx hn hqa hqb hstv hqzv hqxv

/-! ## §7  THE AXIOM GATE — every declaration of this file -/

#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ipPost_cells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.si_binders
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.si_assumes
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.si_ensures
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.nb_binders
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.nb_assumes
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.nb_ensures
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.si_wires_Z
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.mem_siCells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.siCells_dim
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.siCells_consistent
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.siCells_wire
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.siAssumes_cells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.siEnsures_cells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.mem_nbCells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.nbCells_dim
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.nbCells_consistent
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.nbCells_wire
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.nbAssumes_cells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.nbEnsures_cells
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ciCells_wire
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.mask_lo
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ipG_lt
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.testBit_ipG
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.initG_writes
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.testBit_two_mul_hi
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.xorNN_narrow
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_sbit
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_sbit_zero
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.testBit_ipW_lo
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.testBit_ipW_hi
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.notB_flip
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.testBit_ipQ_lo
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.testBit_ipQ_zero
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.testBit_ipQ_hi
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_cPG_join
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_carry_word_join
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_sum_join
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_carry_swap
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_carry_word_stage7
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.stage7_qb_join
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_initG_link
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_initP_full_link
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_notB_link
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_initP2_join
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_initP_shift_link
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_carry_link
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_sumIn_link
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.ip_computeInv_link
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_from_chain
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct_via_chain

end FormalRV.Audit.CainXu2026.SemanticProof
