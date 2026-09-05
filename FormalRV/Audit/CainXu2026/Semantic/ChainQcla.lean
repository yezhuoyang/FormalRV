/-
  FormalRV.Audit.CainXu2026.Semantic.ChainQcla —
  ★★★★★★★★ **THE FIRST CHAINED ROW OF `80_CainXu2026.prog`: `qclaComputeInv` FROM ITS THREE
  CALLEES' PARSED ROWS.**

  ── WHAT THIS IS ─────────────────────────────────────────────────────────────
  `qclaComputeInv_correct` (`QclaCarry` §31) proves the block for its lowering by
  `specTriple_of_basis_relabel` over the WHOLE gate — it computes what
  `carryInv ⨾ cxLevel ⨾ ccxLevel` does to one encoded state and reads the answer off.  It cites
  NOTHING about the `qclaCarryInv`, `qclaInitP` or `qclaInitG` rows: change any of those three
  `spec` blocks in the artifact and that theorem still goes through.

  This file proves the SAME `(block, circuit)` obligation — `qclaComputeInv_from_chain`, whose
  statement is `qclaComputeInv_correct`'s — from

    • `qclaCarryInv_correct`  (the `qclaCarryInv` row),
    • `qclaInitP_correct`     (the `qclaInitP` row),
    • `qclaInitG_correct`     (the `qclaInitG` row),
    • `CellStep.seq` and `CellStep.ofRow` (sequencing and the call rule on cells),

  and nothing else about the circuit.  If any of those three parsed `ensures` texts is wrong, this
  theorem breaks — which is the whole point, and is what `#chain_gate` pins.

  ── THE SHAPE ────────────────────────────────────────────────────────────────
  Write `p := cmpP n u v = xorN(n, u − u%2, v)` and `g := cmpG u v = u &&& v`.  The caller's
  `assumes` (`cmpPost`) and `ensures` (`cmpPre`) sit at the two ends of

     A=u  P=p   Z=carryWord(n,u,v)   X=0
       ──qclaCarryInv(n,lg,qb,st,qz,qx)──▶   A=u  P=p   Z=2·g   X=0
       ──qclaInitP(n−1, qa+st, qb+st, st)─▶  A=u  P=v   Z=2·g   X=0
       ──qclaInitG(n, qa, qb, st, qz)────▶   A=u  P=v   Z=0     X=0

  and THREE arithmetic facts join the rows:

    (1) `cWordPG(n, p, g) = carryWord(n, u, v)`   — `bitWord_cPG_cmp` (§28).  This is what makes
        the caller's `assumes` an instance of `qclaCarryInv`'s.
    (2) `xorN(n−1, u/2, p/2)` has bit `k` equal to `v_{k+1}`  — `testBit_xorNN` twice plus
        `testBit_clear_low`: `p_{k+1} = u_{k+1} ⊕ v_{k+1}` above bit 0, so the `qclaInitP` stage
        cancels `u` out of the `qb` band.  ⚠ WIRE `qb` ITSELF IS NOT A TARGET (the call starts at
        index 1) and it already holds `p₀ = v₀`, because `u − u%2` is even.
    (3) `xorN(n, andN(n,u,v), andN(n,u,v)) = 0`  — `testBit_xorNN`/`testBit_andNN`.  The
        `qclaInitG` stage clears the `qz` band it wrote in the forward direction.  ⚠ WIRE `qz+0`
        IS NOT IN THAT BAND (`q[qz+1, qz+n+1)`) and already holds `0`, because `2·g` is even.

  ── THE LOCALITY ─────────────────────────────────────────────────────────────
  `qclaCarryInv`'s row never mentions the `qa` band, so that band must RIDE across it.  That is
  `carryInvGate_local` (`QclaLocality`), and it is the only genuinely new ingredient: the two
  `Level` stages are single `ccxLevel`/`cxLevel`s whose locality is `gIn_ccxLevel`/`gIn_cxLevel`
  directly.

  ── THE TWO SHAPES OF A LOWERED LOOP ─────────────────────────────────────────
  ⚠ `qclaInitP_correct` and `qclaInitG_correct` state their circuits as `Com` FOLDS, while
  `qclaComputeInv_lower` produces `gateCom dim (computeInvGate …)` — a `Gate` TREE.  They are the
  same command and nothing said so until `gateCom_cxLevel_eq_foldl` /
  `gateCom_ccxLevel_eq_foldl` (`QParamSpec/GateLocality.lean` §3).

  Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.CainXu2026.Semantic.ChainQcla`

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.QclaLocality
-- ★ `cxInitGReq` lives here, and `QclaCarry` does NOT reach it: the two leaf lanes are siblings.
import FormalRV.Audit.CainXu2026.Semantic.QclaCcx

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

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

/-! ## §0  THE TWO LEAF BLOCKS' WRITERS, PINNED TO THE PARSE

`QclaCarry` §1/§29 already NAMES `qcPre`/`qcPost`/`cmpPre`/`cmpPost`.  `qclaInitP` and `qclaInitG`
were proved by `specTriple_of_basis_relabel`, which never names its writers — so the chain, which
must read them AS CELLS, names them here.  Each pin is `rfl` against the parsed block: a change to
the `.prog` text breaks the pin, not the proof below it. -/

/-- the band `q[qz + 1, qz + n + 1)` — `qclaInitG`'s target, ONE ABOVE `qcZBand`'s base. -/
def igZBand : Band :=
  .range .q ((SExpr.var "qz").add (.lit 1)) (((SExpr.var "qz").add (.var "n")).add (.lit 1))

def igAssumesW : Writer :=
  .tensor (.tensor (.ketE (.var "u") qcABand) (.ketE (.var "v") qcPBand))
    (.ketE (.var "z") igZBand)

def igEnsuresW : Writer :=
  .tensor (.tensor (.ketE (.var "u") qcABand) (.ketE (.var "v") qcPBand))
    (.ketE (SExpr.app "xorN"
      [.var "n", .var "z", SExpr.app "andN" [.var "n", .var "u", .var "v"]]) igZBand)

theorem ig_binders : cxInitGReq.binders
    = [("u", some ((SExpr.lit 2).pow (.var "n"))),
       ("v", some ((SExpr.lit 2).pow (.var "n"))),
       ("z", some ((SExpr.lit 2).pow (.var "n")))] := rfl

theorem ig_assumes : cxInitGReq.assumes = some { ket := .w igAssumesW } := rfl

theorem ig_ensures : cxInitGReq.ensures = some { ket := .w igEnsuresW } := rfl

def initPAssumesW : Writer :=
  .tensor (.ketE (.var "u") qcABand) (.ketE (.var "v") qcPBand)

def initPEnsuresW : Writer :=
  .tensor (.ketE (.var "u") qcABand)
    (.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"]) qcPBand)

theorem initP_binders : cxInitPReq.binders
    = [("u", some ((SExpr.lit 2).pow (.var "n"))),
       ("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl

theorem initP_assumes : cxInitPReq.assumes = some { ket := .w initPAssumesW } := rfl

theorem initP_ensures : cxInitPReq.ensures = some { ket := .w initPEnsuresW } := rfl

/-! ## §1  THE BAND WIRES, ONCE

Every band in this file is one of five, and each reads through `wires_strided_q` / `wires_range_q`
with the same three context lookups.  ⚠ `Band.wires` computes the strided cell count as
`(hi − lo + st − 1)/st`; `stride_cells` is what turns that into `n`, and it needs `0 < st`. -/

theorem ci_wires_A (Fc : Nat) (cc : Ctx) (qa st n : Nat) (hst : 0 < st)
    (hqa : cc.lookupVar "qa" = ((qa : ℕ) : ℂ)) (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ))
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) :
    Band.wires cxDefs Fc cc qcABand = strideWires qa st n := by
  show Band.wires cxDefs Fc cc
    (.strided .q (.var "qa") ((SExpr.var "qa").add ((SExpr.var "st").mul (.var "n")))
      (.var "st")) = _
  rw [wires_strided_q cxDefs Fc cc _ _ _ qa (qa + st * n) st (valN_var _ _ _ _ _ hqa)
        (valN_add _ _ _ _ _ qa (st * n) (valN_var _ _ _ _ _ hqa)
          (valN_mul _ _ _ _ _ st n (valN_var _ _ _ _ _ hs) (valN_var _ _ _ _ _ hn)))
        (valN_var _ _ _ _ _ hs) hst,
    show qa + st * n - qa + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]

theorem ci_wires_P (Fc : Nat) (cc : Ctx) (qb st n : Nat) (hst : 0 < st)
    (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ))
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) :
    Band.wires cxDefs Fc cc qcPBand = strideWires qb st n := by
  show Band.wires cxDefs Fc cc
    (.strided .q (.var "qb") ((SExpr.var "qb").add ((SExpr.var "st").mul (.var "n")))
      (.var "st")) = _
  rw [wires_strided_q cxDefs Fc cc _ _ _ qb (qb + st * n) st (valN_var _ _ _ _ _ hqb)
        (valN_add _ _ _ _ _ qb (st * n) (valN_var _ _ _ _ _ hqb)
          (valN_mul _ _ _ _ _ st n (valN_var _ _ _ _ _ hs) (valN_var _ _ _ _ _ hn)))
        (valN_var _ _ _ _ _ hs) hst,
    show qb + st * n - qb + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]

theorem ci_wires_Z (Fc : Nat) (cc : Ctx) (qz n : Nat)
    (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ)) (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) :
    Band.wires cxDefs Fc cc qcZBand = strideWires qz 1 (n + 1) := by
  show Band.wires cxDefs Fc cc
    (.range .q (.var "qz") (((SExpr.var "qz").add (.var "n")).add (.lit 1))) = _
  rw [wires_range_q cxDefs Fc cc _ _ qz (qz + n + 1) (valN_var _ _ _ _ _ hqz)
        (valN_add _ _ _ _ _ (qz + n) 1
          (valN_add _ _ _ _ _ qz n (valN_var _ _ _ _ _ hqz) (valN_var _ _ _ _ _ hn))
          (valN_lit _ _ _ _)),
    show qz + n + 1 - qz = n + 1 from by omega]

theorem ci_wires_X (Fc : Nat) (cc : Ctx) (qx n : Nat)
    (hqx : cc.lookupVar "qx" = ((qx : ℕ) : ℂ)) (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) :
    Band.wires cxDefs Fc cc qcXBand = strideWires qx 1 n := by
  show Band.wires cxDefs Fc cc (.range .q (.var "qx") ((SExpr.var "qx").add (.var "n"))) = _
  rw [wires_range_q cxDefs Fc cc _ _ qx (qx + n) (valN_var _ _ _ _ _ hqx)
        (valN_add _ _ _ _ _ qx n (valN_var _ _ _ _ _ hqx) (valN_var _ _ _ _ _ hn)),
    show qx + n - qx = n from by omega]

theorem ci_wires_GZ (Fc : Nat) (cc : Ctx) (qz n : Nat)
    (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ)) (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) :
    Band.wires cxDefs Fc cc igZBand = strideWires (qz + 1) 1 n := by
  show Band.wires cxDefs Fc cc
    (.range .q ((SExpr.var "qz").add (.lit 1)) (((SExpr.var "qz").add (.var "n")).add (.lit 1)))
      = _
  rw [wires_range_q cxDefs Fc cc _ _ (qz + 1) (qz + n + 1)
        (valN_add _ _ _ _ _ qz 1 (valN_var _ _ _ _ _ hqz) (valN_lit _ _ _ _))
        (valN_add _ _ _ _ _ (qz + n) 1
          (valN_add _ _ _ _ _ qz n (valN_var _ _ _ _ _ hqz) (valN_var _ _ _ _ _ hn))
          (valN_lit _ _ _ _)),
    show qz + n + 1 - (qz + 1) = n from by omega]

/-! ## §2  THE CALLER'S CELLS

One list, four bands, three of them fixed and the fourth (`qz`) carried as a BIT FAMILY — the three
stages differ only in `pv` and `zb`, so every membership/consistency fact is proved once. -/

/-- the four-band layout `qclaComputeInv` works on. -/
def ciCells (n qa qb st qz qx av pv : Nat) (zb : Nat → Bool) : List (Nat × Bool) :=
  (((List.range n).map (fun i => (qa + st * i, Nat.testBit av i))
      ++ (List.range n).map (fun i => (qb + st * i, Nat.testBit pv i)))
      ++ (List.range (n + 1)).map (fun j => (qz + 1 * j, zb j)))
      ++ (List.range n).map (fun w => (qx + 1 * w, false))

theorem mem_ciCells (n qa qb st qz qx av pv : Nat) (zb : Nat → Bool) (p : Nat × Bool) :
    p ∈ ciCells n qa qb st qz qx av pv zb ↔
      (∃ i, i < n ∧ (qa + st * i, Nat.testBit av i) = p)
      ∨ (∃ i, i < n ∧ (qb + st * i, Nat.testBit pv i) = p)
      ∨ (∃ j, j < n + 1 ∧ (qz + 1 * j, zb j) = p)
      ∨ (∃ w, w < n ∧ (qx + 1 * w, false) = p) := by
  simp only [ciCells, List.mem_append, List.mem_map, List.mem_range, or_assoc]

theorem ciCells_dim (n qa qb st qz qx av pv : Nat) (zb : Nat → Bool) (dim : Nat) (hst : 0 < st)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim) :
    ∀ p ∈ ciCells n qa qb st qz qx av pv zb, p.1 < dim := by
  intro p hp
  rw [mem_ciCells] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
  · have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    change qa + st * i < dim; omega
  · have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    change qb + st * i < dim; omega
  · change qz + 1 * j < dim; omega
  · change qx + 1 * w < dim; omega

theorem ciCells_consistent (n qa qb st qz qx av pv : Nat) (zb : Nat → Bool) (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Consistent (ciCells n qa qb st qz qx av pv zb) := by
  intro p hp q hq hpq
  rw [mem_ciCells] at hp hq
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩ <;>
  rcases hq with ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨w', hw', rfl⟩ <;>
    change _ = _ at hpq <;> change _ = _
  · exact congrArg (Nat.testBit av) (Nat.eq_of_mul_eq_mul_left hst (by omega))
  · exact absurd hpq (hab i hi i' hi')
  · exact absurd (show qa + st * i = qz + j' from by omega) (haz i hi j' (by omega))
  · exact absurd (show qa + st * i = qx + w' from by omega) (hax i hi w' hw')
  · exact absurd hpq.symm (hab i' hi' i hi)
  · exact congrArg (Nat.testBit pv) (Nat.eq_of_mul_eq_mul_left hst (by omega))
  · exact absurd (show qb + st * i = qz + j' from by omega) (hbz i hi j' (by omega))
  · exact absurd (show qb + st * i = qx + w' from by omega) (hbx i hi w' hw')
  · exact absurd (show qa + st * i' = qz + j from by omega) (haz i' hi' j (by omega))
  · exact absurd (show qb + st * i' = qz + j from by omega) (hbz i' hi' j (by omega))
  · exact congrArg zb (by omega)
  · exact absurd (show qx + w' = qz + j from by omega) (hzx w' hw' j (by omega))
  · exact absurd (show qa + st * i' = qx + w from by omega) (hax i' hi' w hw)
  · exact absurd (show qb + st * i' = qx + w from by omega) (hbx i' hi' w hw)
  · exact absurd (show qx + w = qz + j' from by omega) (hzx w hw j' (by omega))
  · rfl

/-! ## §3  DECODERS — the parsed writers, as `ciCells`

⚠ THE FUEL IS DIFFERENT IN EVERY ROW, and that is fine: each decoder runs at ITS OWN row's fuel and
produces the SAME fuel-free cell list.  What must NOT differ is the list. -/

/-- the caller's `assumes` (`cmpPost`).  ⚠ Fuel `F + (2n+2)` is `carryWord`'s, not slack. -/
theorem cmpPost_cells (F : Nat) (cc : Ctx) (n qa qb st qz qx u v : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ)) (hqx : cc.lookupVar "qx" = ((qx : ℕ) : ℂ))
    (hu : cc.lookupVar "u" = ((u : ℕ) : ℂ)) (hv : cc.lookupVar "v" = ((v : ℕ) : ℂ)) :
    writerCells cxDefs (F + (2 * n + 2)) cc cmpPost
      = ciCells n qa qb st qz qx u (cmpP n u v)
          (fun j => Nat.testBit (bitWord (carryAtB u v) (n + 1)) j) := by
  have hxor : toN (SExpr.evalF cxDefs (F + (2 * n + 2)) cc
      (SExpr.app "xorN" [.var "n", (SExpr.var "u").sub ((SExpr.var "u").mod (.lit 2)), .var "v"]))
      = cmpP n u v := by
    refine valN_toN ?_
    rw [show F + (2 * n + 2) = (F + n + 1) + (n + 1) from by omega]
    exact xorN_value_at cxDefs cx_xorN_lookup cx_bit_lookup (u - u % 2) v n (F + n + 1) cc _ _ _
      (valN_var _ _ _ _ _ hn)
      (valN_sub _ _ _ _ _ u (u % 2) (valN_var _ _ _ _ _ hu)
        (valN_mod _ _ _ _ _ u 2 (valN_var _ _ _ _ _ hu) (valN_lit _ _ _ _) (by omega))
        (by omega))
      (valN_var _ _ _ _ _ hv)
  have hcw : toN (SExpr.evalF cxDefs (F + (2 * n + 2)) cc
      (SExpr.app "carryWord" [.var "n", .var "u", .var "v"]))
      = bitWord (carryAtB u v) (n + 1) :=
    valN_toN (cx_carryWord_value u v n F cc _ _ _ (valN_var _ _ _ _ _ hn)
      (valN_var _ _ _ _ _ hu) (valN_var _ _ _ _ _ hv))
  show writerCells cxDefs (F + (2 * n + 2)) cc
    (.tensor (.tensor (.tensor (.ketE (.var "u") qcABand)
        (.ketE (SExpr.app "xorN"
          [.var "n", (SExpr.var "u").sub ((SExpr.var "u").mod (.lit 2)), .var "v"]) qcPBand))
      (.ketE (SExpr.app "carryWord" [.var "n", .var "u", .var "v"]) qcZBand))
      (.ketConst false qcXBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qa st n u
        (ci_wires_A _ cc qa st n hst hqa hs hn) (valN_toN (valN_var _ _ _ _ _ hu)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qb st n _ (ci_wires_P _ cc qb st n hst hqb hs hn) hxor,
    cellsEq_ketE_stride cxDefs _ cc _ _ qz 1 (n + 1) _ (ci_wires_Z _ cc qz n hqz hn) hcw,
    cellsEq_ketConst_stride cxDefs _ cc false _ qx 1 n (ci_wires_X _ cc qx n hqx hn)]
  rfl

/-- the caller's `ensures` (`cmpPre`) — the clean layout. -/
theorem cmpPre_cells (Fc : Nat) (cc : Ctx) (n qa qb st qz qx u v : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ)) (hqx : cc.lookupVar "qx" = ((qx : ℕ) : ℂ))
    (hu : cc.lookupVar "u" = ((u : ℕ) : ℂ)) (hv : cc.lookupVar "v" = ((v : ℕ) : ℂ)) :
    writerCells cxDefs Fc cc cmpPre
      = ciCells n qa qb st qz qx u v (fun _ => false) := by
  show writerCells cxDefs Fc cc
    (.tensor (.tensor (.tensor (.ketE (.var "u") qcABand) (.ketE (.var "v") qcPBand))
      (.ketConst false qcZBand)) (.ketConst false qcXBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qa st n u
        (ci_wires_A _ cc qa st n hst hqa hs hn) (valN_toN (valN_var _ _ _ _ _ hu)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qb st n v
        (ci_wires_P _ cc qb st n hst hqb hs hn) (valN_toN (valN_var _ _ _ _ _ hv)),
    cellsEq_ketConst_stride cxDefs _ cc false _ qz 1 (n + 1) (ci_wires_Z _ cc qz n hqz hn),
    cellsEq_ketConst_stride cxDefs _ cc false _ qx 1 n (ci_wires_X _ cc qx n hqx hn)]
  rfl

/-! ### §3b  `qclaCarryInv`'s own two writers, as cells (three bands: `qb`, `qz`, `qx`) -/

/-- the callee's three-band list. -/
def qcCells (n qb st qz qx pv : Nat) (zb : Nat → Bool) : List (Nat × Bool) :=
  ((List.range n).map (fun i => (qb + st * i, Nat.testBit pv i))
      ++ (List.range (n + 1)).map (fun j => (qz + 1 * j, zb j)))
      ++ (List.range n).map (fun w => (qx + 1 * w, false))

theorem mem_qcCells (n qb st qz qx pv : Nat) (zb : Nat → Bool) (p : Nat × Bool) :
    p ∈ qcCells n qb st qz qx pv zb ↔
      (∃ i, i < n ∧ (qb + st * i, Nat.testBit pv i) = p)
      ∨ (∃ j, j < n + 1 ∧ (qz + 1 * j, zb j) = p)
      ∨ (∃ w, w < n ∧ (qx + 1 * w, false) = p) := by
  simp only [qcCells, List.mem_append, List.mem_map, List.mem_range, or_assoc]

/-- `qclaCarryInv`'s `assumes` (`qcPost`) at binders `p, g`. ⚠ fuel `Fc + (n+2)` is `cWordPG`'s. -/
theorem qcPost_cells (Fc : Nat) (cc : Ctx) (n qb st qz qx pv gv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ)) (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hqx : cc.lookupVar "qx" = ((qx : ℕ) : ℂ))
    (hp : cc.lookupVar "p" = ((pv : ℕ) : ℂ)) (hg : cc.lookupVar "g" = ((gv : ℕ) : ℂ)) :
    writerCells cxDefs (Fc + (n + 2)) cc qcPost
      = qcCells n qb st qz qx pv (fun j => Nat.testBit (bitWord (cPG pv gv) (n + 1)) j) := by
  have hcw : toN (SExpr.evalF cxDefs (Fc + (n + 2)) cc
      (SExpr.app "cWordPG" [.var "n", .var "p", .var "g"]))
      = bitWord (cPG pv gv) (n + 1) :=
    valN_toN (cx_cWordPG_value pv gv n Fc cc _ _ _ (valN_var _ _ _ _ _ hn)
      (valN_var _ _ _ _ _ hp) (valN_var _ _ _ _ _ hg))
  show writerCells cxDefs (Fc + (n + 2)) cc
    (.tensor (.tensor (.ketE (.var "p") qcPBand)
      (.ketE (SExpr.app "cWordPG" [.var "n", .var "p", .var "g"]) qcZBand))
      (.ketConst false qcXBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qb st n pv
        (ci_wires_P _ cc qb st n hst hqb hs hn) (valN_toN (valN_var _ _ _ _ _ hp)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qz 1 (n + 1) _ (ci_wires_Z _ cc qz n hqz hn) hcw,
    cellsEq_ketConst_stride cxDefs _ cc false _ qx 1 n (ci_wires_X _ cc qx n hqx hn)]
  rfl

/-- `qclaCarryInv`'s `ensures` (`qcPre`): the `qz` band holds `2·g`. -/
theorem qcPre_cells (Fc : Nat) (cc : Ctx) (n qb st qz qx pv gv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ))
    (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ)) (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hqx : cc.lookupVar "qx" = ((qx : ℕ) : ℂ))
    (hp : cc.lookupVar "p" = ((pv : ℕ) : ℂ)) (hg : cc.lookupVar "g" = ((gv : ℕ) : ℂ)) :
    writerCells cxDefs Fc cc qcPre
      = qcCells n qb st qz qx pv (fun j => Nat.testBit (2 * gv) j) := by
  have h2g : toN (SExpr.evalF cxDefs Fc cc ((SExpr.lit 2).mul (.var "g"))) = 2 * gv :=
    valN_toN (valN_mul _ _ _ _ _ 2 gv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hg))
  show writerCells cxDefs Fc cc
    (.tensor (.tensor (.ketE (.var "p") qcPBand) (.ketE ((SExpr.lit 2).mul (.var "g")) qcZBand))
      (.ketConst false qcXBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qb st n pv
        (ci_wires_P _ cc qb st n hst hqb hs hn) (valN_toN (valN_var _ _ _ _ _ hp)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qz 1 (n + 1) _ (ci_wires_Z _ cc qz n hqz hn) h2g,
    cellsEq_ketConst_stride cxDefs _ cc false _ qx 1 n (ci_wires_X _ cc qx n hqx hn)]
  rfl

/-! ### §3c  `qclaInitP`'s two writers (two bands) and `qclaInitG`'s (three) -/

def initPCells (m qa qb st av vv : Nat) : List (Nat × Bool) :=
  (List.range m).map (fun i => (qa + st * i, Nat.testBit av i))
    ++ (List.range m).map (fun i => (qb + st * i, Nat.testBit vv i))

theorem mem_initPCells (m qa qb st av vv : Nat) (p : Nat × Bool) :
    p ∈ initPCells m qa qb st av vv ↔
      (∃ i, i < m ∧ (qa + st * i, Nat.testBit av i) = p)
      ∨ (∃ i, i < m ∧ (qb + st * i, Nat.testBit vv i) = p) := by
  simp only [initPCells, List.mem_append, List.mem_map, List.mem_range]

theorem initPAssumes_cells (Fc : Nat) (cc : Ctx) (m qa qb st av vv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((m : ℕ) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ))
    (hu : cc.lookupVar "u" = ((av : ℕ) : ℂ)) (hv : cc.lookupVar "v" = ((vv : ℕ) : ℂ)) :
    writerCells cxDefs Fc cc initPAssumesW = initPCells m qa qb st av vv := by
  show writerCells cxDefs Fc cc
    (.tensor (.ketE (.var "u") qcABand) (.ketE (.var "v") qcPBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qa st m av
        (ci_wires_A _ cc qa st m hst hqa hs hn) (valN_toN (valN_var _ _ _ _ _ hu)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qb st m vv
        (ci_wires_P _ cc qb st m hst hqb hs hn) (valN_toN (valN_var _ _ _ _ _ hv))]
  rfl

theorem initPEnsures_cells (Fc : Nat) (cc : Ctx) (m qa qb st av vv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((m : ℕ) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ))
    (hu : cc.lookupVar "u" = ((av : ℕ) : ℂ)) (hv : cc.lookupVar "v" = ((vv : ℕ) : ℂ)) :
    writerCells cxDefs (Fc + (m + 1)) cc initPEnsuresW
      = initPCells m qa qb st av (xorNN m av vv) := by
  have hxor : toN (SExpr.evalF cxDefs (Fc + (m + 1)) cc
      (SExpr.app "xorN" [.var "n", .var "u", .var "v"])) = xorNN m av vv :=
    valN_toN (xorN_value_at cxDefs cx_xorN_lookup cx_bit_lookup av vv m Fc cc _ _ _
      (valN_var _ _ _ _ _ hn) (valN_var _ _ _ _ _ hu) (valN_var _ _ _ _ _ hv))
  show writerCells cxDefs (Fc + (m + 1)) cc
    (.tensor (.ketE (.var "u") qcABand)
      (.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"]) qcPBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qa st m av
        (ci_wires_A _ cc qa st m hst hqa hs hn) (valN_toN (valN_var _ _ _ _ _ hu)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qb st m _ (ci_wires_P _ cc qb st m hst hqb hs hn) hxor]
  rfl

def igCells (n qa qb st qz av vv : Nat) (zv : Nat) : List (Nat × Bool) :=
  ((List.range n).map (fun i => (qa + st * i, Nat.testBit av i))
      ++ (List.range n).map (fun i => (qb + st * i, Nat.testBit vv i)))
      ++ (List.range n).map (fun k => (qz + 1 + 1 * k, Nat.testBit zv k))

theorem mem_igCells (n qa qb st qz av vv zv : Nat) (p : Nat × Bool) :
    p ∈ igCells n qa qb st qz av vv zv ↔
      (∃ i, i < n ∧ (qa + st * i, Nat.testBit av i) = p)
      ∨ (∃ i, i < n ∧ (qb + st * i, Nat.testBit vv i) = p)
      ∨ (∃ k, k < n ∧ (qz + 1 + 1 * k, Nat.testBit zv k) = p) := by
  simp only [igCells, List.mem_append, List.mem_map, List.mem_range, or_assoc]

theorem igAssumes_cells (Fc : Nat) (cc : Ctx) (n qa qb st qz av vv zv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hu : cc.lookupVar "u" = ((av : ℕ) : ℂ)) (hv : cc.lookupVar "v" = ((vv : ℕ) : ℂ))
    (hz : cc.lookupVar "z" = ((zv : ℕ) : ℂ)) :
    writerCells cxDefs Fc cc igAssumesW = igCells n qa qb st qz av vv zv := by
  show writerCells cxDefs Fc cc
    (.tensor (.tensor (.ketE (.var "u") qcABand) (.ketE (.var "v") qcPBand))
      (.ketE (.var "z") igZBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qa st n av
        (ci_wires_A _ cc qa st n hst hqa hs hn) (valN_toN (valN_var _ _ _ _ _ hu)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qb st n vv
        (ci_wires_P _ cc qb st n hst hqb hs hn) (valN_toN (valN_var _ _ _ _ _ hv)),
    cellsEq_ketE_stride cxDefs _ cc _ _ (qz + 1) 1 n zv
        (ci_wires_GZ _ cc qz n hqz hn) (valN_toN (valN_var _ _ _ _ _ hz))]
  rfl

/-- ⚠ FUEL `(Fc+1) + (n+1)`: the OUTER `xorN` needs its argument at `Fc+1+n`, and the INNER `andN`
    chain delivers at `Fc + (n+1)` — the same number.  That is `qclaInitG_correct`'s own fuel. -/
theorem igEnsures_cells (Fc : Nat) (cc : Ctx) (n qa qb st qz av vv zv : Nat) (hst : 0 < st)
    (hn : cc.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hs : cc.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqz : cc.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hu : cc.lookupVar "u" = ((av : ℕ) : ℂ)) (hv : cc.lookupVar "v" = ((vv : ℕ) : ℂ))
    (hz : cc.lookupVar "z" = ((zv : ℕ) : ℂ)) :
    writerCells cxDefs ((Fc + 1) + (n + 1)) cc igEnsuresW
      = igCells n qa qb st qz av vv (xorNN n zv (andNN n av vv)) := by
  have hand : SExpr.evalF cxDefs (Fc + (n + 1)) cc
      (SExpr.app "andN" [.var "n", .var "u", .var "v"]) = ((andNN n av vv : Nat) : ℂ) :=
    andN_value_at cxDefs cx_andN_lookup cx_bit_lookup av vv n Fc cc _ _ _
      (valN_var _ _ _ _ _ hn) (valN_var _ _ _ _ _ hu) (valN_var _ _ _ _ _ hv)
  have hxor : toN (SExpr.evalF cxDefs ((Fc + 1) + (n + 1)) cc
      (SExpr.app "xorN"
        [.var "n", .var "z", SExpr.app "andN" [.var "n", .var "u", .var "v"]]))
      = xorNN n zv (andNN n av vv) :=
    valN_toN (xorN_value_at cxDefs cx_xorN_lookup cx_bit_lookup zv (andNN n av vv) n (Fc + 1) cc
      _ _ _ (valN_var _ _ _ _ _ hn) (valN_var _ _ _ _ _ hz)
      (by rw [show Fc + 1 + n = Fc + (n + 1) from by omega]; exact hand))
  show writerCells cxDefs ((Fc + 1) + (n + 1)) cc
    (.tensor (.tensor (.ketE (.var "u") qcABand) (.ketE (.var "v") qcPBand))
      (.ketE (SExpr.app "xorN"
        [.var "n", .var "z", SExpr.app "andN" [.var "n", .var "u", .var "v"]]) igZBand)) = _
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride cxDefs _ cc _ _ qa st n av
        (ci_wires_A _ cc qa st n hst hqa hs hn) (valN_toN (valN_var _ _ _ _ _ hu)),
    cellsEq_ketE_stride cxDefs _ cc _ _ qb st n vv
        (ci_wires_P _ cc qb st n hst hqb hs hn) (valN_toN (valN_var _ _ _ _ _ hv)),
    cellsEq_ketE_stride cxDefs _ cc _ _ (qz + 1) 1 n _ (ci_wires_GZ _ cc qz n hqz hn) hxor]
  rfl

/-! ## §4  BIT ARITHMETIC — the three facts that join the rows

Each is one line, and each is the reason a stage's `ensures` is the next stage's `assumes`.
⚠ (2) and (3) are also where the OFF-BY-ONE lives: `qclaInitP` starts at index 1 and `qclaInitG`
writes `q[qz+1, …)`, so wire `qb` and wire `qz` are NOT touched and must already hold the right
bit.  Both do, and for the same reason — `u − u%2` and `2·g` are EVEN. -/

theorem testBit_two_mul_zero (g : Nat) : Nat.testBit (2 * g) 0 = false := by
  rw [Nat.testBit_zero]
  simp only [decide_eq_false_iff_not]
  omega

theorem testBit_two_mul_succ (g k : Nat) : Nat.testBit (2 * g) (k + 1) = Nat.testBit g k := by
  rw [Nat.testBit_add_one, show 2 * g / 2 = g from by omega]

theorem testBit_div_two (u k : Nat) : Nat.testBit (u / 2) k = Nat.testBit u (k + 1) :=
  (Nat.testBit_add_one u k).symm

theorem testBit_clear_low_zero (u : Nat) : Nat.testBit (u - u % 2) 0 = false := by
  rw [Nat.testBit_zero]
  simp only [decide_eq_false_iff_not]
  omega

theorem cmpG_lt (u v n : Nat) (hu : u < 2 ^ n) : cmpG u v < 2 ^ n :=
  lt_of_le_of_lt (Nat.and_le_left) hu

/-- ★★ (2) — the `qclaInitP` stage cancels `u` out of the `qb` band ABOVE BIT 0. -/
theorem initP_cancels (n u v k : Nat) (hu : u < 2 ^ n) (hv : v < 2 ^ n) (hk : k + 1 < n) :
    Nat.testBit (xorNN (n - 1) (u / 2) (cmpP n u v / 2)) k = Nat.testBit v (k + 1) := by
  rw [testBit_xorNN _ _ (n - 1) k (by omega), testBit_div_two, testBit_div_two,
    testBit_cmpP n u v hu hv (k + 1) (by omega)]
  cases Nat.testBit u (k + 1) <;> cases Nat.testBit v (k + 1) <;> rfl

/-- ★★ …and wire `qb` itself already holds `v₀`, because `u − u%2` is even. -/
theorem cmpP_bit_zero (n u v : Nat) (h0n : 0 < n) :
    Nat.testBit (cmpP n u v) 0 = Nat.testBit v 0 := by
  rw [cmpP, testBit_xorNN _ _ n 0 h0n, testBit_clear_low_zero]
  cases Nat.testBit v 0 <;> rfl

/-- ★★ (3) — the `qclaInitG` stage clears the `qz` band it wrote. -/
theorem initG_clears (n u v k : Nat) (hk : k < n) :
    Nat.testBit (xorNN n (andNN n u v) (andNN n u v)) k = false := by
  rw [testBit_xorNN _ _ n k hk]
  cases Nat.testBit (andNN n u v) k <;> rfl

/-- ★★ …and the `qz` band's bit `k+1` after `qclaCarryInv` IS `andN`'s bit `k`. -/
theorem two_mul_cmpG_bit (n u v k : Nat) (hk : k < n) :
    Nat.testBit (2 * cmpG u v) (k + 1) = Nat.testBit (andNN n u v) k := by
  rw [testBit_two_mul_succ, testBit_andNN _ _ n k hk, cmpG, Nat.testBit_and]

/-! ## §5  THE WIRE SETS OF THE THREE CALLEES' `assumes`

`CellStep.ofRow` fixes the window to "the wires of `Lpre`".  These three lemmas are what turn that
back into a band predicate — the form `gIn` proves locality at. -/

theorem qcCells_wire (n qb st qz qx pv : Nat) (zb : Nat → Bool) (q : Nat) :
    (∃ p ∈ qcCells n qb st qz qx pv zb, p.1 = q) ↔ qcWin n qb st qz qx q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_qcCells] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨j, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨w, hw, by omega⟩)
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨_, (mem_qcCells n qb st qz qx pv zb _).2 (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨_, (mem_qcCells n qb st qz qx pv zb _).2
        (Or.inr (Or.inl ⟨j, by omega, rfl⟩)), by change qz + 1 * j = qz + j; omega⟩
    · exact ⟨_, (mem_qcCells n qb st qz qx pv zb _).2
        (Or.inr (Or.inr ⟨w, hw, rfl⟩)), by change qx + 1 * w = qx + w; omega⟩

/-- the `qclaInitP` call's window: the two operand bands FROM INDEX ONE. -/
def initPWin (m qa qb st : Nat) (q : Nat) : Prop :=
  (∃ i, i < m ∧ q = qa + st * i) ∨ (∃ i, i < m ∧ q = qb + st * i)

theorem initPCells_wire (m qa qb st av vv : Nat) (q : Nat) :
    (∃ p ∈ initPCells m qa qb st av vv, p.1 = q) ↔ initPWin m qa qb st q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_initPCells] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨_, (mem_initPCells m qa qb st av vv _).2 (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨_, (mem_initPCells m qa qb st av vv _).2 (Or.inr ⟨i, hi, rfl⟩), rfl⟩

/-- the `qclaInitG` call's window: the two operand bands and `q[qz+1, qz+n+1)`. -/
def initGWin (n qa qb st qz : Nat) (q : Nat) : Prop :=
  (∃ i, i < n ∧ q = qa + st * i) ∨ (∃ i, i < n ∧ q = qb + st * i)
    ∨ (∃ k, k < n ∧ q = qz + 1 + k)

theorem igCells_wire (n qa qb st qz av vv zv : Nat) (q : Nat) :
    (∃ p ∈ igCells n qa qb st qz av vv zv, p.1 = q) ↔ initGWin n qa qb st qz q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_igCells] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, hk, by omega⟩)
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨_, (mem_igCells n qa qb st qz av vv zv _).2 (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨_, (mem_igCells n qa qb st qz av vv zv _).2 (Or.inr (Or.inl ⟨i, hi, rfl⟩)), rfl⟩
    · exact ⟨_, (mem_igCells n qa qb st qz av vv zv _).2
        (Or.inr (Or.inr ⟨k, hk, rfl⟩)), by change qz + 1 + 1 * k = qz + 1 + k; omega⟩

/-! ### §5b  the three callees' cell lists are in range and consistent -/

theorem qcCells_dim (n qb st qz qx pv : Nat) (zb : Nat → Bool) (dim : Nat) (hst : 0 < st)
    (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim) (hxd : qx + n ≤ dim) :
    ∀ p ∈ qcCells n qb st qz qx pv zb, p.1 < dim := by
  intro p hp
  rw [mem_qcCells] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
  · have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    change qb + st * i < dim; omega
  · change qz + 1 * j < dim; omega
  · change qx + 1 * w < dim; omega

theorem qcCells_consistent (n qb st qz qx pv : Nat) (zb : Nat → Bool) (hst : 0 < st)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Consistent (qcCells n qb st qz qx pv zb) := by
  intro p hp q hq hpq
  rw [mem_qcCells] at hp hq
  rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩ <;>
  rcases hq with ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨w', hw', rfl⟩ <;>
    change _ = _ at hpq <;> change _ = _
  · exact congrArg (Nat.testBit pv) (Nat.eq_of_mul_eq_mul_left hst (by omega))
  · exact absurd (show qb + st * i = qz + j' from by omega) (hbz i hi j' (by omega))
  · exact absurd (show qb + st * i = qx + w' from by omega) (hbx i hi w' hw')
  · exact absurd (show qb + st * i' = qz + j from by omega) (hbz i' hi' j (by omega))
  · exact congrArg zb (by omega)
  · exact absurd (show qx + w' = qz + j from by omega) (hzx w' hw' j (by omega))
  · exact absurd (show qb + st * i' = qx + w from by omega) (hbx i' hi' w hw)
  · exact absurd (show qx + w = qz + j' from by omega) (hzx w hw j' (by omega))
  · rfl

theorem initPCells_dim (m qa qb st av vv : Nat) (dim : Nat) (hst : 0 < st)
    (had : qa + st * m ≤ dim) (hbd : qb + st * m ≤ dim) :
    ∀ p ∈ initPCells m qa qb st av vv, p.1 < dim := by
  intro p hp
  rw [mem_initPCells] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    (have : st * i < st * m := (Nat.mul_lt_mul_left hst).mpr hi)
  · change qa + st * i < dim; omega
  · change qb + st * i < dim; omega

theorem initPCells_consistent (m qa qb st av vv : Nat) (hst : 0 < st)
    (hab : ∀ i, i < m → ∀ j, j < m → qa + st * i ≠ qb + st * j) :
    Consistent (initPCells m qa qb st av vv) := by
  intro p hp q hq hpq
  rw [mem_initPCells] at hp hq
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
  rcases hq with ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩ <;>
    change _ = _ at hpq <;> change _ = _
  · exact congrArg (Nat.testBit av) (Nat.eq_of_mul_eq_mul_left hst (by omega))
  · exact absurd hpq (hab i hi i' hi')
  · exact absurd hpq.symm (hab i' hi' i hi)
  · exact congrArg (Nat.testBit vv) (Nat.eq_of_mul_eq_mul_left hst (by omega))

theorem igCells_dim (n qa qb st qz av vv zv : Nat) (dim : Nat) (hst : 0 < st)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim) :
    ∀ p ∈ igCells n qa qb st qz av vv zv, p.1 < dim := by
  intro p hp
  rw [mem_igCells] at hp
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
  · have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    change qa + st * i < dim; omega
  · have : st * i < st * n := (Nat.mul_lt_mul_left hst).mpr hi
    change qb + st * i < dim; omega
  · change qz + 1 + 1 * k < dim; omega

theorem igCells_consistent (n qa qb st qz av vv zv : Nat) (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qz + j + 1)
    (hbz : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j + 1) :
    Consistent (igCells n qa qb st qz av vv zv) := by
  intro p hp q hq hpq
  rw [mem_igCells] at hp hq
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ <;>
  rcases hq with ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨k', hk', rfl⟩ <;>
    change _ = _ at hpq <;> change _ = _
  · exact congrArg (Nat.testBit av) (Nat.eq_of_mul_eq_mul_left hst (by omega))
  · exact absurd hpq (hab i hi i' hi')
  · exact absurd (show qa + st * i = qz + k' + 1 from by omega) (haz i hi k' hk')
  · exact absurd hpq.symm (hab i' hi' i hi)
  · exact congrArg (Nat.testBit vv) (Nat.eq_of_mul_eq_mul_left hst (by omega))
  · exact absurd (show qb + st * i = qz + k' + 1 from by omega) (hbz i hi k' hk')
  · exact absurd (show qa + st * i' = qz + k + 1 from by omega) (haz i' hi' k hk)
  · exact absurd (show qb + st * i' = qz + k + 1 from by omega) (hbz i' hi' k hk)
  · exact congrArg (Nat.testBit zv) (by omega)

/-! ## §6  THE THREE LINKS — one per callee row

Each is `CellStep.ofRow` at that callee's `assumes`-cells, and each has the SAME five obligations:
the pre-list sits inside the caller's (`hpre`), the callee's own post is what its row says
(`hMc`, from `specTriple_meets`), and the caller's post splits by whether a wire is in the callee's
window (`hM` / `hpostF`).  ⚠ The `exfalso` branches are not padding: they are exactly the
disjointness the artifact's `requires` states, and dropping any one of them makes the link false. -/

/-- ★★★★★ **LINK 1 — `qclaCarryInv`'s ROW.**  It moves the `qz` band from `carryWord(n,u,v)` to
    `2·g`; the `qa` band is outside its window and RIDES (`carryInvGate_local`).

⚠ The join to the caller is `bitWord_cPG_cmp`: the callee's `assumes` names `cWordPG(n, p, g)`,
the caller's names `carryWord(n, u, v)`, and at `p = cmpP n u v`, `g = cmpG u v` they are the same
word.  That is the ONE arithmetic fact this link contributes. -/
theorem carryInv_link (F : Nat) (cc : Ctx) (dim n lg qa qb st qz qx u v : Nat)
    (hst : 0 < st) (h0n : 0 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hn : cc.lookupVar "n" = ((n : Nat) : ℂ)) (hqb : cc.lookupVar "qb" = ((qb : Nat) : ℂ))
    (hs : cc.lookupVar "st" = ((st : Nat) : ℂ)) (hqz : cc.lookupVar "qz" = ((qz : Nat) : ℂ))
    (hqx : cc.lookupVar "qx" = ((qx : Nat) : ℂ)) :
    CellStep dim (gateCom dim (carryInvGate n lg qb st qz qx))
      (ciCells n qa qb st qz qx u (cmpP n u v)
        (fun j => Nat.testBit (bitWord (carryAtB u v) (n + 1)) j))
      (ciCells n qa qb st qz qx u (cmpP n u v) (fun j => Nat.testBit (2 * cmpG u v) j)) := by
  have hpair : IsPairChannel dim (gateCom dim (carryInvGate n lg qb st qz qx))
      (Gate.applyNat (carryInvGate n lg qb st qz qx)) :=
    IsPairChannel.gateCom dim _
      (carryInvGate_wellTyped dim n lg qb st qz qx hst h0n hbd hzd hxd hbz hbx hzx)
  have hrow := qclaCarryInv_correct F cc dim n lg qb st qz qx hst h0n hlo hhi hbd hzd hxd
    hbz hbx hzx hn hqb hs hqz hqx
  have hAinv : cxCarryInvReq.assumes = some { ket := Ket.w qcPost } := rfl
  have hEinv : cxCarryInvReq.ensures = some { ket := Ket.w qcPre } := rfl
  have hm := specTriple_meets (wpre := qcPost) (wpost := qcPre) hAinv rfl rfl hEinv rfl rfl
    hpair hrow
  rw [show cxCarryInvReq.binders = cxCarryReq.binders from rfl, qc_binders] at hm
  have hnP : (cc.withVar "p" ((cmpP n u v : Nat) : ℂ)).lookupVar "n" = ((n : Nat) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hb1 : cmpP n u v < toN (SExpr.evalF cxDefs (F + (n + 2)) cc ((SExpr.lit 2).pow (.var "n"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))]
    exact xorNN_lt n (u - u % 2) v
  have hb2 : cmpG u v < toN (SExpr.evalF cxDefs (F + (n + 2))
      (cc.withVar "p" ((cmpP n u v : Nat) : ℂ)) ((SExpr.lit 2).pow (.var "n"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hnP))]
    exact cmpG_lt u v n hu
  have hm2 := hm (cmpP n u v) hb1 (cmpG u v) hb2
  set cc1 : Ctx := (cc.withVar "p" ((cmpP n u v : Nat) : ℂ)).withVar "g" ((cmpG u v : Nat) : ℂ)
    with hcc1
  have hn1 : cc1.lookupVar "n" = ((n : Nat) : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hqb1 : cc1.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb
  have hs1 : cc1.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hs
  have hqz1 : cc1.lookupVar "qz" = ((qz : Nat) : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hqz
  have hqx1 : cc1.lookupVar "qx" = ((qx : Nat) : ℂ) := by
    rw [hcc1]; simpa [Ctx.withVar, Ctx.lookupVar] using hqx
  have hp1 : cc1.lookupVar "p" = ((cmpP n u v : Nat) : ℂ) := by
    rw [hcc1]; simp [Ctx.withVar, Ctx.lookupVar]
  have hg1 : cc1.lookupVar "g" = ((cmpG u v : Nat) : ℂ) := by rw [hcc1]; rfl
  have hPost := qcPost_cells F cc1 n qb st qz qx (cmpP n u v) (cmpG u v) hst hn1 hqb1 hs1 hqz1
    hqx1 hp1 hg1
  rw [bitWord_cPG_cmp n u v hu hv (n + 1)] at hPost
  have hPre := qcPre_cells (F + (n + 2)) cc1 n qb st qz qx (cmpP n u v) (cmpG u v) hst hn1 hqb1
    hs1 hqz1 hqx1 hp1 hg1
  -- ⚠ `underBinders … [] c k` is `k c` only after the EMPTY-list arm reduces; `rw` cannot see
  --   through it, so name the reduced form (defeq) before rewriting.
  have hm3 : (∀ p ∈ writerCells cxDefs (F + (n + 2)) cc1 qcPre, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs (F + (n + 2)) cc1 qcPre,
        Gate.applyNat (carryInvGate n lg qb st qz qx)
          (basisOf cxDefs (F + (n + 2)) cc1 qcPost (fun _ => false)) p.1 = p.2 := hm2
  rw [hPre] at hm3
  have hMc := hm3 (qcCells_dim n qb st qz qx (cmpP n u v) _ dim hst hbd hzd hxd)
  have hg0 : ∀ p ∈ qcCells n qb st qz qx (cmpP n u v)
      (fun j => Nat.testBit (bitWord (carryAtB u v) (n + 1)) j),
      basisOf cxDefs (F + (n + 2)) cc1 qcPost (fun _ => false) p.1 = p.2 := by
    rw [← hPost]
    exact basisOf_meets cxDefs (F + (n + 2)) cc1 qcPost rfl
      (by rw [hPost]; exact qcCells_consistent n qb st qz qx _ _ hst hbz hbx hzx) _
  refine CellStep.ofRow (gateCom dim (carryInvGate n lg qb st qz qx)) _ hpair _ _
    (qcCells n qb st qz qx (cmpP n u v)
      (fun j => Nat.testBit (bitWord (carryAtB u v) (n + 1)) j))
    (qcCells n qb st qz qx (cmpP n u v) (fun j => Nat.testBit (2 * cmpG u v) j))
    (basisOf cxDefs (F + (n + 2)) cc1 qcPost (fun _ => false))
    (WindowLocal.mono (carryInvGate_local n lg qb st qz qx)
      (fun q hq => (qcCells_wire n qb st qz qx _ _ q).mpr hq))
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    ?_ hg0 hMc ?_ ?_
  · intro p hp
    rw [mem_qcCells] at hp
    rw [mem_ciCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))
  · intro p hp hwin
    rw [mem_ciCells] at hp
    rw [mem_qcCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exfalso
      rcases (qcCells_wire n qb st qz qx _ _ (qa + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨j', hj', he⟩ | ⟨w', hw', he⟩
      · exact hab i hi i' hi' he
      · exact haz i hi j' hj' he
      · exact hax i hi w' hw' he
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr ⟨w, hw, rfl⟩)
  · intro p hp hnw
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact absurd ((qcCells_wire n qb st qz qx _ _ _).mpr (Or.inl ⟨i, hi, rfl⟩)) hnw
    · exact absurd ((qcCells_wire n qb st qz qx _ _ _).mpr
        (Or.inr (Or.inl ⟨j, by omega, by omega⟩))) hnw
    · exact absurd ((qcCells_wire n qb st qz qx _ _ _).mpr
        (Or.inr (Or.inr ⟨w, hw, by omega⟩))) hnw

/-! ### §6b  the index shift `qa + st·i = (qa+st) + st·(i−1)`

`qclaInitP` is called at base `qa+st` and width `n−1`, so its index `k` is the caller's `k+1`.
Every appearance of that is one of these two lines; `omega` cannot do it (`st·i` is a product of
two variables) and `ring` needs the successor form. -/

theorem shift_index_up (base st k : Nat) : base + st + st * k = base + st * (k + 1) := by ring

theorem shift_index_down (base st i : Nat) (hi : 0 < i) :
    base + st * i = base + st + st * (i - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [shift_index_up]

/-- ★★★★★ **LINK 2 — `qclaInitP`'s ROW.**  Called at `(n−1, qa+st, qb+st, st)`, it XORs `u`'s
    bits `1 … n−1` into the `qb` band and so replaces `p` by `v` THERE.

⚠ WIRE `qb` IS NOT IN THE CALL'S WINDOW, and the caller's post needs `v₀` on it — which is
already true, by `cmpP_bit_zero`.  Drop that lemma and `hpostF` fails.
★ The `qz` and `qx` bands are carried as an opaque family `zb`: this link says nothing about them,
which is exactly why it composes with links 1 and 3. -/
theorem initP_link (F : Nat) (cc : Ctx) (dim n qa qb st qz qx u v : Nat) (zb : Nat → Bool)
    (hst : 0 < st) (h1n : 1 < n)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hs : cc.lookupVar "st" = ((st : Nat) : ℂ)) :
    CellStep dim (gateCom dim (cxLevel (qa + st) st (qb + st) st (n - 1)))
      (ciCells n qa qb st qz qx u (cmpP n u v) zb)
      (ciCells n qa qb st qz qx u v zb) := by
  have hstn : st + st * (n - 1) = st * n := by
    conv_rhs => rw [show n = (n - 1) + 1 from by omega]
    ring
  have hstle : st ≤ st * n := Nat.le_mul_of_pos_right st (by omega)
  have h0d : 0 < dim := by omega
  have hpow : (2 : Nat) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 from by omega]
    ring
  -- the callee's context: `n ↦ n−1`, `qa ↦ qa+st`, `qb ↦ qb+st`
  set ccP : Ctx := ((cc.withVar "n" (((n - 1 : Nat)) : ℂ)).withVar "qa" (((qa + st : Nat)) : ℂ)).withVar
    "qb" (((qb + st : Nat)) : ℂ) with hccP
  have hnP : ccP.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccP]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqaP : ccP.lookupVar "qa" = (((qa + st : Nat)) : ℂ) := by
    rw [hccP]; simp [Ctx.withVar, Ctx.lookupVar]
  have hqbP : ccP.lookupVar "qb" = (((qb + st : Nat)) : ℂ) := by rw [hccP]; rfl
  have hsP : ccP.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccP]; simpa [Ctx.withVar, Ctx.lookupVar] using hs
  have hdisjP : ∀ i, i < n - 1 → ∀ j, j < n - 1 →
      (qa + st) + st * i ≠ (qb + st) + st * j := by
    intro i hi j hj
    rw [shift_index_up, shift_index_up]
    exact hab (i + 1) (by omega) (j + 1) (by omega)
  have hwtP : Gate.WellTyped dim (cxLevel (qa + st) st (qb + st) st (n - 1)) := by
    refine cxLevel_wellTyped dim (qa + st) st (qb + st) st h0d (n - 1) (fun k hk => ?_)
    have h1 : st * (k + 1) < st * n := (Nat.mul_lt_mul_left hst).mpr (by omega)
    refine ⟨?_, ?_, hdisjP k hk k hk⟩
    · rw [shift_index_up]; omega
    · rw [shift_index_up]; omega
  have hpairP : IsPairChannel dim (gateCom dim (cxLevel (qa + st) st (qb + st) st (n - 1)))
      (Gate.applyNat (cxLevel (qa + st) st (qb + st) st (n - 1))) :=
    IsPairChannel.gateCom dim _ hwtP
  have hrowP := qclaInitP_correct F dim (n - 1) (qa + st) (qb + st) st ccP hnP hqaP hqbP hsP hst
    hdisjP (by omega) (by omega)
  rw [(gateCom_cxLevel_eq_foldl dim (qa + st) st (qb + st) st (n - 1)).symm] at hrowP
  have hm := specTriple_meets (wpre := initPAssumesW) (wpost := initPEnsuresW)
    initP_assumes rfl rfl initP_ensures rfl rfl hpairP hrowP
  rw [initP_binders] at hm
  have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = (((n - 1 : Nat)) : ℂ) → ∀ x : Nat, x < 2 ^ (n - 1) →
      x < toN (SExpr.evalF cxDefs (F + ((n - 1) + 1)) c' ((SExpr.lit 2).pow (.var "n"))) := by
    intro c' hc' x hx
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (n - 1) (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
    exact hx
  have hnP' : (ccP.withVar "u" (((u / 2 : Nat)) : ℂ)).lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hnP
  have hm2 := hm (u / 2) (hbnd ccP hnP _ (by omega)) (cmpP n u v / 2)
    (hbnd _ hnP' _ (by have := xorNN_lt n (u - u % 2) v; rw [cmpP]; omega))
  set ccP1 : Ctx := (ccP.withVar "u" (((u / 2 : Nat)) : ℂ)).withVar "v"
    (((cmpP n u v / 2 : Nat)) : ℂ) with hccP1
  have hn1 : ccP1.lookupVar "n" = (((n - 1 : Nat)) : ℂ) := by
    rw [hccP1]; simpa [Ctx.withVar, Ctx.lookupVar] using hnP
  have hqa1 : ccP1.lookupVar "qa" = (((qa + st : Nat)) : ℂ) := by
    rw [hccP1]; simpa [Ctx.withVar, Ctx.lookupVar] using hqaP
  have hqb1 : ccP1.lookupVar "qb" = (((qb + st : Nat)) : ℂ) := by
    rw [hccP1]; simpa [Ctx.withVar, Ctx.lookupVar] using hqbP
  have hs1 : ccP1.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccP1]; simpa [Ctx.withVar, Ctx.lookupVar] using hsP
  have hu1 : ccP1.lookupVar "u" = (((u / 2 : Nat)) : ℂ) := by
    rw [hccP1]; simp [Ctx.withVar, Ctx.lookupVar]
  have hv1 : ccP1.lookupVar "v" = (((cmpP n u v / 2 : Nat)) : ℂ) := by rw [hccP1]; rfl
  have hA := initPAssumes_cells (F + ((n - 1) + 1)) ccP1 (n - 1) (qa + st) (qb + st) st (u / 2)
    (cmpP n u v / 2) hst hn1 hqa1 hqb1 hs1 hu1 hv1
  have hE := initPEnsures_cells F ccP1 (n - 1) (qa + st) (qb + st) st (u / 2) (cmpP n u v / 2)
    hst hn1 hqa1 hqb1 hs1 hu1 hv1
  have hm3 : (∀ p ∈ writerCells cxDefs (F + ((n - 1) + 1)) ccP1 initPEnsuresW, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs (F + ((n - 1) + 1)) ccP1 initPEnsuresW,
        Gate.applyNat (cxLevel (qa + st) st (qb + st) st (n - 1))
          (basisOf cxDefs (F + ((n - 1) + 1)) ccP1 initPAssumesW (fun _ => false)) p.1 = p.2 := hm2
  rw [hE] at hm3
  have hMc := hm3 (initPCells_dim (n - 1) (qa + st) (qb + st) st (u / 2) _ dim hst
    (by omega) (by omega))
  have hg0 : ∀ p ∈ initPCells (n - 1) (qa + st) (qb + st) st (u / 2) (cmpP n u v / 2),
      basisOf cxDefs (F + ((n - 1) + 1)) ccP1 initPAssumesW (fun _ => false) p.1 = p.2 := by
    rw [← hA]
    exact basisOf_meets cxDefs (F + ((n - 1) + 1)) ccP1 initPAssumesW rfl
      (by rw [hA]; exact initPCells_consistent (n - 1) (qa + st) (qb + st) st _ _ hst hdisjP) _
  refine CellStep.ofRow (gateCom dim (cxLevel (qa + st) st (qb + st) st (n - 1))) _ hpairP _ _
    (initPCells (n - 1) (qa + st) (qb + st) st (u / 2) (cmpP n u v / 2))
    (initPCells (n - 1) (qa + st) (qb + st) st (u / 2)
      (xorNN (n - 1) (u / 2) (cmpP n u v / 2)))
    (basisOf cxDefs (F + ((n - 1) + 1)) ccP1 initPAssumesW (fun _ => false))
    (WindowLocal.mono
      (WindowLocal.ofGIn (initPWin (n - 1) (qa + st) (qb + st) st) _
        (gIn_cxLevel (initPWin (n - 1) (qa + st) (qb + st) st) (qa + st) st (qb + st) st (n - 1)
          (fun k hk => ⟨Or.inl ⟨k, hk, rfl⟩, Or.inr ⟨k, hk, rfl⟩⟩)))
      (fun q hq => (initPCells_wire (n - 1) (qa + st) (qb + st) st _ _ q).mpr hq))
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    ?_ hg0 hMc ?_ ?_
  · intro p hp
    rw [mem_initPCells] at hp
    rw [mem_ciCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i + 1, by omega, by rw [shift_index_up, testBit_div_two]⟩
    · exact Or.inr (Or.inl ⟨i + 1, by omega, by rw [shift_index_up, testBit_div_two]⟩)
  · intro p hp hwin
    rw [mem_ciCells] at hp
    rw [mem_initPCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · rcases (initPCells_wire (n - 1) (qa + st) (qb + st) st _ _ (qa + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · have hii : i = i' + 1 := by
          refine Nat.eq_of_mul_eq_mul_left hst ?_
          have h1 := shift_index_up qa st i'
          omega
        subst hii
        exact Or.inl ⟨i', hi', by rw [shift_index_up, testBit_div_two]⟩
      · exact absurd (by rw [shift_index_up] at he; exact he)
          (hab i hi (i' + 1) (by omega))
    · rcases (initPCells_wire (n - 1) (qa + st) (qb + st) st _ _ (qb + st * i)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · exact absurd (by rw [shift_index_up] at he; exact he.symm)
          (hab (i' + 1) (by omega) i hi)
      · have hii : i = i' + 1 := by
          refine Nat.eq_of_mul_eq_mul_left hst ?_
          have h1 := shift_index_up qb st i'
          omega
        subst hii
        exact Or.inr ⟨i', hi', by
          rw [shift_index_up, initP_cancels n u v i' hu hv (by omega)]⟩
    · exfalso
      rcases (initPCells_wire (n - 1) (qa + st) (qb + st) st _ _ (qz + 1 * j)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · rw [shift_index_up] at he
        exact haz (i' + 1) (by omega) j (by omega) (by omega)
      · rw [shift_index_up] at he
        exact hbz (i' + 1) (by omega) j (by omega) (by omega)
    · exfalso
      rcases (initPCells_wire (n - 1) (qa + st) (qb + st) st _ _ (qx + 1 * w)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩
      · rw [shift_index_up] at he
        exact hax (i' + 1) (by omega) w hw (by omega)
      · rw [shift_index_up] at he
        exact hbx (i' + 1) (by omega) w hw (by omega)
  · intro p hp hnw
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact Or.inl ⟨0, by omega, rfl⟩
      · exact absurd ((initPCells_wire (n - 1) (qa + st) (qb + st) st _ _ _).mpr
          (Or.inl ⟨i - 1, by omega, shift_index_down qa st i hipos⟩)) hnw
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact Or.inr (Or.inl ⟨0, by omega, by rw [cmpP_bit_zero n u v (by omega)]⟩)
      · exact absurd ((initPCells_wire (n - 1) (qa + st) (qb + st) st _ _ _).mpr
          (Or.inr ⟨i - 1, by omega, shift_index_down qb st i hipos⟩)) hnw
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))

/-- ★★★★★ **LINK 3 — `qclaInitG`'s ROW.**  It XORs `u ∧ v` into `q[qz+1, qz+n+1)`, which the
    carry stage has just left holding exactly that word; the band goes to zero.

⚠ WIRE `qz` IS NOT IN THE CALL'S BAND, and the caller's post needs `0` on it — already true,
because `2·g` is even (`testBit_two_mul_zero`).  Drop that and `hpostF` fails. -/
theorem initG_link (F : Nat) (cc : Ctx) (dim n qa qb st qz qx u v : Nat)
    (hst : 0 < st) (h0n : 0 < n)
    (had : qa + st * n ≤ dim) (hbd : qb + st * n ≤ dim) (hzd : qz + n + 1 ≤ dim)
    (hxd : qx + n ≤ dim)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qz + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hax : ∀ i, i < n → ∀ w, w < n → qa + st * i ≠ qx + w)
    (hbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (hzx : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hn : cc.lookupVar "n" = ((n : Nat) : ℂ)) (hqa : cc.lookupVar "qa" = ((qa : Nat) : ℂ))
    (hqb : cc.lookupVar "qb" = ((qb : Nat) : ℂ)) (hs : cc.lookupVar "st" = ((st : Nat) : ℂ))
    (hqz : cc.lookupVar "qz" = ((qz : Nat) : ℂ)) :
    CellStep dim (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 n))
      (ciCells n qa qb st qz qx u v (fun j => Nat.testBit (2 * cmpG u v) j))
      (ciCells n qa qb st qz qx u v (fun _ => false)) := by
  have hstle : st ≤ st * n := Nat.le_mul_of_pos_right st (by omega)
  have h0d : 0 < dim := by omega
  have hwtG : Gate.WellTyped dim (ccxLevel qa st qb st (qz + 1) 1 n) := by
    refine ccxLevel_wellTyped dim qa st qb st (qz + 1) 1 h0d n (fun k hk => ?_)
    have h1 : st * k < st * n := (Nat.mul_lt_mul_left hst).mpr hk
    exact ⟨by omega, by omega, by omega, hab k hk k hk,
      by have := haz k hk (k + 1) (by omega); omega,
      by have := hbz k hk (k + 1) (by omega); omega⟩
  have hpairG : IsPairChannel dim (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 n))
      (Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 n)) :=
    IsPairChannel.gateCom dim _ hwtG
  have hrowG := qclaInitG_correct F dim n qa qb st qz cc hn hqa hqb hs hqz hst hab
    (fun i hi j hj => by have := haz i hi (j + 1) (by omega); omega)
    (fun i hi j hj => by have := hbz i hi (j + 1) (by omega); omega)
    had hbd hzd
  have hfold : (List.range n).foldl (fun acc k => Com.useq acc
      (Com.embedU (BaseUCom.CCX (qa + st * k) (qb + st * k) (qz + k + 1)))) Com.cskip
      = gateCom dim (ccxLevel qa st qb st (qz + 1) 1 n) := by
    rw [gateCom_ccxLevel_eq_foldl dim qa st qb st (qz + 1) 1 n]
    simp only [show ∀ k : Nat, qz + 1 + 1 * k = qz + k + 1 from fun k => by omega]
  rw [hfold] at hrowG
  have hm := specTriple_meets (wpre := igAssumesW) (wpost := igEnsuresW)
    ig_assumes rfl rfl ig_ensures rfl rfl hpairG hrowG
  rw [ig_binders] at hm
  have hbnd : ∀ (c' : Ctx), c'.lookupVar "n" = ((n : Nat) : ℂ) → ∀ x : Nat, x < 2 ^ n →
      x < toN (SExpr.evalF cxDefs ((F + 1) + (n + 1)) c' ((SExpr.lit 2).pow (.var "n"))) := by
    intro c' hc' x hx
    rw [valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hc'))]
    exact hx
  have hnU : (cc.withVar "u" ((u : Nat) : ℂ)).lookupVar "n" = ((n : Nat) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hnUV : ((cc.withVar "u" ((u : Nat) : ℂ)).withVar "v"
      ((v : Nat) : ℂ)).lookupVar "n" = ((n : Nat) : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hm2 := hm u (hbnd cc hn u hu) v (hbnd _ hnU v hv) (andNN n u v)
    (hbnd _ hnUV _ (andNN_lt n u v))
  set ccG : Ctx := ((cc.withVar "u" ((u : Nat) : ℂ)).withVar "v" ((v : Nat) : ℂ)).withVar "z"
    (((andNN n u v : Nat)) : ℂ) with hccG
  have hn1 : ccG.lookupVar "n" = ((n : Nat) : ℂ) := by
    rw [hccG]; simpa [Ctx.withVar, Ctx.lookupVar] using hn
  have hqa1 : ccG.lookupVar "qa" = ((qa : Nat) : ℂ) := by
    rw [hccG]; simpa [Ctx.withVar, Ctx.lookupVar] using hqa
  have hqb1 : ccG.lookupVar "qb" = ((qb : Nat) : ℂ) := by
    rw [hccG]; simpa [Ctx.withVar, Ctx.lookupVar] using hqb
  have hs1 : ccG.lookupVar "st" = ((st : Nat) : ℂ) := by
    rw [hccG]; simpa [Ctx.withVar, Ctx.lookupVar] using hs
  have hqz1 : ccG.lookupVar "qz" = ((qz : Nat) : ℂ) := by
    rw [hccG]; simpa [Ctx.withVar, Ctx.lookupVar] using hqz
  have hu1 : ccG.lookupVar "u" = ((u : Nat) : ℂ) := by
    rw [hccG]; simp [Ctx.withVar, Ctx.lookupVar]
  have hv1 : ccG.lookupVar "v" = ((v : Nat) : ℂ) := by
    rw [hccG]; simp [Ctx.withVar, Ctx.lookupVar]
  have hz1 : ccG.lookupVar "z" = (((andNN n u v : Nat)) : ℂ) := by rw [hccG]; rfl
  have hA := igAssumes_cells ((F + 1) + (n + 1)) ccG n qa qb st qz u v (andNN n u v) hst hn1
    hqa1 hqb1 hs1 hqz1 hu1 hv1 hz1
  have hE := igEnsures_cells F ccG n qa qb st qz u v (andNN n u v) hst hn1 hqa1 hqb1 hs1 hqz1
    hu1 hv1 hz1
  have hm3 : (∀ p ∈ writerCells cxDefs ((F + 1) + (n + 1)) ccG igEnsuresW, p.1 < dim) →
      ∀ p ∈ writerCells cxDefs ((F + 1) + (n + 1)) ccG igEnsuresW,
        Gate.applyNat (ccxLevel qa st qb st (qz + 1) 1 n)
          (basisOf cxDefs ((F + 1) + (n + 1)) ccG igAssumesW (fun _ => false)) p.1 = p.2 := hm2
  rw [hE] at hm3
  have hMc := hm3 (igCells_dim n qa qb st qz u v _ dim hst had hbd hzd)
  have hg0 : ∀ p ∈ igCells n qa qb st qz u v (andNN n u v),
      basisOf cxDefs ((F + 1) + (n + 1)) ccG igAssumesW (fun _ => false) p.1 = p.2 := by
    rw [← hA]
    exact basisOf_meets cxDefs ((F + 1) + (n + 1)) ccG igAssumesW rfl
      (by
        rw [hA]
        exact igCells_consistent n qa qb st qz u v _ hst hab
          (fun i hi j hj ↦ by have := haz i hi (j + 1) (by omega); omega)
          (fun i hi j hj ↦ by have := hbz i hi (j + 1) (by omega); omega)) _
  refine CellStep.ofRow (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 n)) _ hpairG _ _
    (igCells n qa qb st qz u v (andNN n u v))
    (igCells n qa qb st qz u v (xorNN n (andNN n u v) (andNN n u v)))
    (basisOf cxDefs ((F + 1) + (n + 1)) ccG igAssumesW (fun _ => false))
    (WindowLocal.mono
      (WindowLocal.ofGIn (initGWin n qa qb st qz) _
        (gIn_ccxLevel (initGWin n qa qb st qz) qa st qb st (qz + 1) 1 n
          (fun k hk => ⟨Or.inl ⟨k, hk, rfl⟩, Or.inr (Or.inl ⟨k, hk, rfl⟩),
            Or.inr (Or.inr ⟨k, hk, by omega⟩)⟩)))
      (fun q hq => (igCells_wire n qa qb st qz _ _ _ q).mpr hq))
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    (ciCells_dim n qa qb st qz qx u _ _ dim hst had hbd hzd hxd)
    ?_ hg0 hMc ?_ ?_
  · intro p hp
    rw [mem_igCells] at hp
    rw [mem_ciCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k + 1, by omega, by
        rw [show qz + 1 * (k + 1) = qz + 1 + 1 * k from by omega,
          two_mul_cmpG_bit n u v k hk]⟩))
  · intro p hp hwin
    rw [mem_ciCells] at hp
    rw [mem_igCells]
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · rcases (igCells_wire n qa qb st qz _ _ _ (qz + 1 * j)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩ | ⟨k, hk, he⟩
      · exact absurd (show qa + st * i' = qz + j from by omega) (haz i' hi' j (by omega))
      · exact absurd (show qb + st * i' = qz + j from by omega) (hbz i' hi' j (by omega))
      · exact Or.inr (Or.inr ⟨k, hk, by
          rw [show qz + 1 * j = qz + 1 + 1 * k from by omega, initG_clears n u v k hk]⟩)
    · exfalso
      rcases (igCells_wire n qa qb st qz _ _ _ (qx + 1 * w)).mp hwin with
        ⟨i', hi', he⟩ | ⟨i', hi', he⟩ | ⟨k, hk, he⟩
      · exact hax i' hi' w hw (by omega)
      · exact hbx i' hi' w hw (by omega)
      · exact hzx w hw (k + 1) (by omega) (by omega)
  · intro p hp hnw
    rw [mem_ciCells] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
    · exact absurd ((igCells_wire n qa qb st qz _ _ _ _).mpr (Or.inl ⟨i, hi, rfl⟩)) hnw
    · exact absurd ((igCells_wire n qa qb st qz _ _ _ _).mpr
        (Or.inr (Or.inl ⟨i, hi, rfl⟩))) hnw
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by rw [testBit_two_mul_zero]⟩))
      · exact absurd ((igCells_wire n qa qb st qz _ _ _ _).mpr
          (Or.inr (Or.inr ⟨j - 1, by omega, by omega⟩))) hnw
    · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))

/-! ## §7  ★★★★★★★★ THE ROW — `qclaComputeInv` FROM ITS THREE CALLEES

`specTriple_of_cellStep` takes the parsed `assumes` to the parsed `ensures`; the three links do the
work; `CellStep.seq` twice is the whole composition.  ⚠ `gateCom dim (Gate.seq g h)` IS
`Com.useq (gateCom dim g) (gateCom dim h)` — definitionally — so the `show` below is free and no
lowering lemma is needed to split the circuit. -/

theorem qclaComputeInv_from_chain (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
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
    specTriple cxComputeInvReq cxDefs (F + (2 * n + 2)) c dim
      (gateCom dim (computeInvGate n lg qa qb st qz qx)) := by
  refine specTriple_of_cellStep (wpre := cmpPost) (wpost := cmpPre)
    cmpInv_assumes rfl rfl cmpInv_ensures rfl rfl ?_
  rw [cmpInv_binders, cmp_binders]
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
  -- ⚠ the binder list is EXHAUSTED but `underBinders … [] c k` is `k c` only after that arm
  --   reduces; `rw` cannot see through it.  Name the reduced goal (defeq) first.
  show (∀ p ∈ writerCells cxDefs (F + (2 * n + 2)) cc cmpPost, p.1 < dim) ∧
    Consistent (writerCells cxDefs (F + (2 * n + 2)) cc cmpPost) ∧
    CellStep dim (gateCom dim (computeInvGate n lg qa qb st qz qx))
      (writerCells cxDefs (F + (2 * n + 2)) cc cmpPost)
      (writerCells cxDefs (F + (2 * n + 2)) cc cmpPre)
  rw [cmpPost_cells F cc n qa qb st qz qx ju jv hst hnc hqac hqbc hsc hqzc hqxc huc hvc,
    cmpPre_cells (F + (2 * n + 2)) cc n qa qb st qz qx ju jv hst hnc hqac hqbc hsc hqzc hqxc
      huc hvc]
  refine ⟨ciCells_dim n qa qb st qz qx ju _ _ dim hst had hbd hzd hxd,
    ciCells_consistent n qa qb st qz qx ju _ _ hst hab haz hbz hax hbx hzx, ?_⟩
  show CellStep dim (Com.useq (gateCom dim (carryInvGate n lg qb st qz qx))
    (Com.useq (gateCom dim (cxLevel (qa + st) st (qb + st) st (n - 1)))
      (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 n)))) _ _
  exact CellStep.seq
    (carryInv_link F cc dim n lg qa qb st qz qx ju jv hst (by omega) hlo hhi had hbd hzd hxd
      hab haz hbz hax hbx hzx hju hjv hnc hqbc hsc hqzc hqxc)
    (CellStep.seq
      (initP_link F cc dim n qa qb st qz qx ju jv _ hst h1n had hbd hzd hxd hab haz hbz hax hbx
        hju hjv hsc)
      (initG_link F cc dim n qa qb st qz qx ju jv hst (by omega) had hbd hzd hxd hab haz hbz
        hax hbx hzx hju hjv hnc hqac hqbc hsc hqzc))

/-- ★★★★★★ **THE TWIN.**  Statement-identical to `qclaComputeInv_correct` (`QclaCarry` §31), but
proved from the three parsed rows rather than from the composite gate's action. -/
theorem qclaComputeInv_correct_via_chain (F : Nat) (c : Ctx) (dim n lg qa qb st qz qx : Nat)
    (hst : 0 < st) (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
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
    specTriple cxComputeInvReq cxDefs (F + (2 * n + 2)) c dim
      (gateCom dim (computeInvGate n lg qa qb st qz qx)) :=
  qclaComputeInv_from_chain F c dim n lg qa qb st qz qx hst h1n hlo hhi had hbd hzd hxd
    hab haz hbz hax hbx hzx hn hqa hqb hstv hqzv hqxv

#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.carryInv_link
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.initP_link
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.initG_link
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_from_chain
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct_via_chain

end FormalRV.Audit.CainXu2026.SemanticProof
