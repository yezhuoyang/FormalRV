/-
  FormalRV.Audit.Vanilla.ChainModMulMCP —
  ★★★★★★★★ **THE SIXTH LINK: `encodeAdapter(bits) ⨾ modMulInPlace(bits,N,a,ainv) @ shift(bits) ⨾
  encodeAdapter(bits)` IS THE `modMulMCP` ROW — BY THE `encodeAdapter` ROW (TWICE) AND THE
  `modMulInPlace` ROW, TRANSPORTED BY AN OFFSET.**

  ── WHAT THIS IS ─────────────────────────────────────────────────────────────
  `modMulMCP_correct` (`Audit/Textbook/Proof.lean`) proves the `modMulMCP` block for the corpus
  lowering by transplanting the `Arithmetic/` state lemma of `modmult_MCP_gate`.  It cites
  NOTHING about the `encodeAdapter` or `modMulInPlace` rows.

  This file proves the SAME `(block, circuit)` obligation — `modMulMCP_from_chain`, whose
  statement is `modMulMCP_correct`'s — from
    • `encodeAdapter_correct`      (the `encodeAdapter` row, a LEAF proved from its parse),
    • `modMulInPlace_from_chain`   (the `modMulInPlace` row, itself chained five links deep),
    • `CellStep.seq` and `CellStep.ofCallCells` (sequencing and the call rule on cells),
  and ONE arithmetic-layer arrow for the `@ shift(bits)` statement:
  `Gate.applyNat_shift_at_hi` — a shifted gate acts on `q ≥ off` as the gate acts on
  `r ↦ f (off + r)` at `q − off`.

  ── THE SHAPE ────────────────────────────────────────────────────────────────
  The `modMulMCP` layout is `[0, 4·bits+3)`: data `rev(bits, u)` on `[0, bits)`, zeros above.
  On cells (`x := (a·u) mod N`):
      mcpCellL bits u   ─encodeAdapter─────────▶  midCells bits 0 u
                        ─modMulInPlace @ shift──▶  midCells bits 0 x
                        ─encodeAdapter─────────▶  mcpCellL bits x
  where `midCells bits 0 u` is `modMulInPlace`'s clean layout `mmCells bits 0 u` SHIFTED UP by
  `bits`, with zeros on `[0, bits)`.  The adapter's window is the UNION of two intervals
  (`[0, bits)` and `[3·bits+3, 4·bits+3)`), so its locality is proved from a per-wire predicate
  (`gIn`) rather than an interval (`gWithin`).  The shifted callee's window is
  `[bits, 4·bits+3)`; its `specTriple_meets` fact is about `π = applyNat (candidate)` on an
  UNSHIFTED assignment `g0`, and the caller's channel acts by `applyNat (Gate.shift bits candidate)`
  on `q ↦ g0 (q − bits)` — `applyNat_shift_at_hi` closes the gap with no Com-level transport.

  ── ⚠ CARRIED UP FROM THE FIFTH LINK ─────────────────────────────────────────
  `modMulMCP`'s parsed `requires` does not entail `modMulConst`'s conjunct
  `∀ w < bits, 0 < (a·2^w) mod N` (counter-model `N = 2`), so this row too carries
  `hnp : ∀ j, N ≠ 2^j`.  The legacy `modMulMCP_correct` needs no such hypothesis.

  Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.Vanilla.ChainModMulMCP`
-/
import FormalRV.Audit.Textbook.Semantic.Composition.ChainModMulInPlace
-- ★ the general locality rail: `gIn`, `WindowLocal.ofGIn`, the loop-family combinators, the
--   `gateCom (ascGate …) = foldl …` bridge, and `CellStep.ofRow`.
import FormalRV.QParamSpec.GateLocality

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §0  two facts about `rev` -/

theorem testBit_revN_revN (n x i : Nat) (hi : i < n) :
    Nat.testBit (revN n (revN n x)) i = Nat.testBit x i := by
  rw [testBit_revN n _ i hi, testBit_revN n x (n-1-i) (by omega)]
  congr 1; omega

theorem testBit_revN_zero (n i : Nat) (hi : i < n) : Nat.testBit (revN n 0) i = false := by
  rw [testBit_revN n 0 i hi, Nat.zero_testBit]

/-! ## §1  locality: `gIn` NOW LIVES ON THE GENERAL RAIL

⚠⚠ MOVED 2026-09-03 to `FormalRV/QParamSpec/GateLocality.lean` §1: `gIn` and
`WindowLocal.ofGIn` are the locality predicate EVERY chain link's `hloc` goes through — the
paper lanes need them too — and an example-named home made them invisible.  They resolve here
unqualified through this file's `open FormalRV.QParamSpec.CallFrame`.

★ `gWithin_shift` STAYS: `Gate.shift` is an `Arithmetic/ModMult` definition, and the general
rail sits UNDER that layer. -/

/-- `gWithin` transports along `Gate.shift`. -/
theorem gWithin_shift (off lo hi : Nat) :
    ∀ g : Gate, gWithin lo hi g → gWithin (off + lo) (off + hi) (Gate.shift off g) := by
  intro g
  induction g with
  | I => intro _; trivial
  | X q =>
      intro h
      have h' : lo ≤ q ∧ q < hi := h
      show off + lo ≤ off + q ∧ off + q < off + hi
      omega
  | CX c t =>
      intro h
      have h' : (lo ≤ c ∧ c < hi) ∧ (lo ≤ t ∧ t < hi) := h
      show (off + lo ≤ off + c ∧ off + c < off + hi) ∧ (off + lo ≤ off + t ∧ off + t < off + hi)
      omega
  | CCX a b c =>
      intro h
      have h' : (lo ≤ a ∧ a < hi) ∧ (lo ≤ b ∧ b < hi) ∧ (lo ≤ c ∧ c < hi) := h
      show (off + lo ≤ off + a ∧ off + a < off + hi) ∧ (off + lo ≤ off + b ∧ off + b < off + hi)
        ∧ (off + lo ≤ off + c ∧ off + c < off + hi)
      omega
  | seq g h ihg ihh => intro hs; exact ⟨ihg hs.1, ihh hs.2⟩

/-- the adapter's window: the data register and the top register. -/
abbrev W1 (bits : Nat) (q : Nat) : Prop := q < bits ∨ (3*bits+3 ≤ q ∧ q < 4*bits+3)

/-- the shifted callee's window: everything above the data register. -/
abbrev W2 (bits : Nat) (q : Nat) : Prop := bits ≤ q ∧ q < 4*bits+3

theorem revSwapAux_gIn (bits : Nat) :
    ∀ k, k ≤ bits → gIn (W1 bits) (reverse_register_swap_aux bits 0 (3*bits+3) k) := by
  intro k
  induction k with
  | zero => intro _; trivial
  | succ k ih =>
      intro hk
      refine ⟨ih (by omega), ?_⟩
      show gIn (W1 bits)
        (Gate.seq (Gate.CX (0 + k) ((3*bits+3) + (bits-1-k)))
          (Gate.seq (Gate.CX ((3*bits+3) + (bits-1-k)) (0 + k))
            (Gate.CX (0 + k) ((3*bits+3) + (bits-1-k)))))
      exact ⟨⟨Or.inl (by omega), Or.inr ⟨by omega, by omega⟩⟩,
        ⟨Or.inr ⟨by omega, by omega⟩, Or.inl (by omega)⟩,
        ⟨Or.inl (by omega), Or.inr ⟨by omega, by omega⟩⟩⟩

theorem adapter_local (bits : Nat) :
    WindowLocal (W1 bits) (Gate.applyNat (encode_to_mult_adapter bits)) := by
  refine WindowLocal.ofGIn (W1 bits) _ ?_
  show gIn (W1 bits) (reverse_register_swap bits 0 (bits + mult_control_idx bits 0))
  rw [show bits + mult_control_idx bits 0 = 3*bits+3 from by
        show bits + (2 + (2*bits + 1) + 0) = _; omega]
  exact revSwapAux_gIn bits bits (le_refl _)

theorem shifted_local (bits N a ainv : Nat) (hb1 : 1 ≤ bits) :
    WindowLocal (W2 bits) (Gate.applyNat (modmult_inplace_shifted bits N a ainv)) := by
  have hw : gWithin (bits + 0) (bits + (3*bits+3))
      (Gate.shift bits (modmult_inplace_candidate bits N a ainv)) :=
    gWithin_shift bits 0 (3*bits+3) _
      (gWithin_of_wellTyped (3*bits+3) _
        (modmult_inplace_candidate_wellTyped_tight bits N a ainv (3*bits+3) hb1 (le_refl _)))
  have hl := WindowLocal.applyNat (bits + 0) (bits + (3*bits+3)) _ hw
  show WindowLocal (W2 bits) (Gate.applyNat (Gate.shift bits (modmult_inplace_candidate bits N a ainv)))
  exact hl.mono (fun q hq => by
    obtain ⟨h1, h2⟩ := hq
    show bits ≤ q ∧ q < 4*bits+3
    omega)

/-- ★ the shift arrow in the form the call rule needs: the shifted gate on `q ↦ g0 (q − off)` at
    `off + q` is the gate on `g0` at `q`. -/
theorem applyNat_shift_on_shifted (off : Nat) (g : Gate) (g0 : BasisFn) (q : Nat) :
    Gate.applyNat (Gate.shift off g) (fun r => g0 (r - off)) (off + q) = Gate.applyNat g g0 q := by
  rw [Gate.applyNat_shift_at_hi off g _ (off + q) (Nat.le_add_right off q), Nat.add_sub_cancel_left]
  congr 1
  funext r
  show g0 (off + r - off) = g0 r
  rw [Nat.add_sub_cancel_left]

/-! ## §2  pair channels: the adapter as `gateCom`, the straight-line embed via its collapse -/

theorem adapterCom_eq_gateCom (dim bits : Nat) :
    (List.range bits).foldl
        (fun acc r => Com.useq acc (swapCom dim (0 + r) ((3*bits+3) + (bits-1-r)))) Com.cskip
      = gateCom dim (encode_to_mult_adapter bits) := by
  rw [revSwapFold_eq_gateCom dim bits 0 (3*bits+3) bits]
  show _ = gateCom dim (reverse_register_swap_aux bits 0 (bits + mult_control_idx bits 0) bits)
  rw [show bits + mult_control_idx bits 0 = 3*bits+3 from by
        show bits + (2 + (2*bits + 1) + 0) = _; omega]

/-- ★ a straight-line circuit's lowering is a pair channel with action `applyNat (gateShift off g)`
    — from `toBaseCom_c_equiv_embedU_toGate` (the collapse) and `IsPairChannel.embedU`. -/
theorem IsPairChannel.ofStraightLine (dim : Nat) (hd : 0 < dim) (c : Circ)
    (hfrag : straightLine c = true) (env : List (String × Nat)) (off : Nat) (g : Gate)
    (hg : c.toGate? env [] = some g)
    (hwt : Gate.WellTyped dim (gateShift off g))
    (C : BaseCom dim) (hC : c.toBaseCom [] dim env off = some C) :
    IsPairChannel dim C (Gate.applyNat (gateShift off g)) := by
  have hce := toBaseCom_c_equiv_embedU_toGate dim hd [] c hfrag env off g hg
  rw [hC] at hce
  have hce' : c_eval C = c_eval (Com.embedU (Gate.toUCom dim (gateShift off g))) := hce
  intro f h
  rw [hce']
  exact IsPairChannel.embedU dim _ _ (uc_eval_toUCom_acts_on_basis dim (gateShift off g) hwt) f h

/-! ## §3  the cells -/

/-- the parsed `modMulMCP` layout on cells: `rev(bits, x)` on `[0, bits)`, zeros on
    `[bits, 4·bits+3)`. -/
def mcpCellL (bits x : Nat) : List (Nat × Bool) :=
  (List.range bits).map (fun i => (0 + 1*i, Nat.testBit (revN bits x) i))
    ++ (List.range (3*bits+3)).map (fun i => (bits + 1*i, false))

theorem mem_mcpCellL (bits x : Nat) (p : Nat × Bool) :
    p ∈ mcpCellL bits x ↔
      (∃ i, i < bits ∧ (0 + 1*i, Nat.testBit (revN bits x) i) = p)
      ∨ (∃ i, i < 3*bits+3 ∧ (bits + 1*i, false) = p) := by
  simp only [mcpCellL, List.mem_append, List.mem_map, List.mem_range]

theorem mcpCellL_dim (bits x dim : Nat) (hdim : 4*bits+3 ≤ dim) :
    ∀ p ∈ mcpCellL bits x, p.1 < dim := by
  rintro ⟨w, b⟩ hp
  simp only [mem_mcpCellL, Prod.mk.injEq] at hp
  change w < dim
  rcases hp with ⟨i, hi, h1, _⟩ | ⟨i, hi, h1, _⟩ <;> omega

theorem mcpCellL_consistent (bits x : Nat) : Consistent (mcpCellL bits x) := by
  rintro ⟨w, b⟩ hp ⟨w', b'⟩ hq hpq
  simp only [mem_mcpCellL, Prod.mk.injEq] at hp hq
  change w = w' at hpq
  change b = b'
  rcases hp with ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ <;>
  rcases hq with ⟨j, hj, g1, g2⟩ | ⟨j, hj, g1, g2⟩ <;>
  subst h2 <;> subst g2 <;>
  first | rfl | (exfalso; omega) | (rw [show i = j by omega])

/-- decode the parsed `modMulMCP` writer (data expression `val`) into `mcpCellL`. -/
theorem mcp_cells (F : Nat) (cc : Ctx) (bits jx : Nat) (val : SExpr)
    (hval : SExpr.evalF shDefs (F+(bits+1)) cc val = (jx : ℂ))
    (hnc : cc.lookupVar "bits" = (bits : ℂ)) :
    writerCells shDefs (F+(bits+2)) cc (mcpWv val) = mcpCellL bits jx := by
  have hn1 := valN_var shDefs (F+(bits+1)) cc "bits" bits hnc
  have hn2 := valN_var shDefs (F+(bits+2)) cc "bits" bits hnc
  rw [mcpWv]
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride shDefs (F+(bits+2)) cc _ _ 0 1 bits (revN bits jx)
        (wires_mcpData shDefs _ cc bits hn2)
        (valN_toN (sh_rev_value F cc (.var "bits") val bits jx hn1 hval)),
      cellsEq_ketConst_stride shDefs _ cc false _ bits 1 (3*bits+3)
        (wires_mcpZero shDefs _ cc bits hn2)]
  rfl

/-- the `encodeAdapter` layout on cells: `xA` on `[0, bits)`, `xB` on `[3·bits+3, 4·bits+3)`. -/
def rsCells (bits xA xB : Nat) : List (Nat × Bool) :=
  (List.range bits).map (fun i => (0 + 1*i, Nat.testBit xA i))
    ++ (List.range bits).map (fun i => ((3*bits+3) + 1*i, Nat.testBit xB i))

theorem mem_rsCells (bits xA xB : Nat) (p : Nat × Bool) :
    p ∈ rsCells bits xA xB ↔
      (∃ i, i < bits ∧ (0 + 1*i, Nat.testBit xA i) = p)
      ∨ (∃ i, i < bits ∧ ((3*bits+3) + 1*i, Nat.testBit xB i) = p) := by
  simp only [rsCells, List.mem_append, List.mem_map, List.mem_range]

theorem rsCells_dim (bits xA xB dim : Nat) (hdim : 4*bits+3 ≤ dim) :
    ∀ p ∈ rsCells bits xA xB, p.1 < dim := by
  rintro ⟨w, b⟩ hp
  simp only [mem_rsCells, Prod.mk.injEq] at hp
  change w < dim
  rcases hp with ⟨i, hi, h1, _⟩ | ⟨i, hi, h1, _⟩ <;> omega

theorem rsCells_consistent (bits xA xB : Nat) : Consistent (rsCells bits xA xB) := by
  rintro ⟨w, b⟩ hp ⟨w', b'⟩ hq hpq
  simp only [mem_rsCells, Prod.mk.injEq] at hp hq
  change w = w' at hpq
  change b = b'
  rcases hp with ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ <;>
  rcases hq with ⟨j, hj, g1, g2⟩ | ⟨j, hj, g1, g2⟩ <;>
  subst h2 <;> subst g2 <;>
  first | rfl | (exfalso; omega) | (rw [show i = j by omega])

/-- decode the parsed `encodeAdapter` `assumes` writer. -/
theorem rs_cells_assumes (G : Nat) (cc : Ctx) (bits ju jv : Nat)
    (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (huc : cc.lookupVar "u" = ((ju : Nat) : ℂ)) (hvc : cc.lookupVar "v" = ((jv : Nat) : ℂ)) :
    writerCells shDefs G cc (rsAssumesW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)))
      = rsCells bits ju jv := by
  have hn := valN_var shDefs G cc "bits" bits hnc
  rw [rsAssumesW]
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride shDefs G cc _ _ 0 1 bits ju
        (wires_range2 shDefs G cc _ _ 0 bits (valN_lit _ _ _ _) (by rw [Nat.zero_add]; exact hn))
        (valN_toN (valN_var _ _ _ _ _ huc)),
      cellsEq_ketE_stride shDefs G cc _ _ (3*bits+3) 1 bits jv
        (wires_range2 shDefs G cc _ _ (3*bits+3) bits
          (valN_add _ _ _ _ _ (3*bits) 3
            (valN_mul _ _ _ _ _ 3 bits (valN_lit _ _ _ _) hn) (valN_lit _ _ _ _))
          (by
            rw [show 3*bits+3+bits = 4*bits+3 from by omega]
            exact valN_add _ _ _ _ _ (4*bits) 3
              (valN_mul _ _ _ _ _ 4 bits (valN_lit _ _ _ _) hn) (valN_lit _ _ _ _)))
        (valN_toN (valN_var _ _ _ _ _ hvc))]
  rfl

/-- decode the parsed `encodeAdapter` `ensures` writer: the two registers trade, reversed. -/
theorem rs_cells_ensures (F : Nat) (cc : Ctx) (bits ju jv : Nat)
    (hnc : cc.lookupVar "bits" = (bits : ℂ))
    (huc : cc.lookupVar "u" = ((ju : Nat) : ℂ)) (hvc : cc.lookupVar "v" = ((jv : Nat) : ℂ)) :
    writerCells shDefs (F+(bits+2)) cc (rsEnsuresW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)) (.var "bits"))
      = rsCells bits (revN bits jv) (revN bits ju) := by
  have hn1 := valN_var shDefs (F+(bits+1)) cc "bits" bits hnc
  have hn := valN_var shDefs (F+(bits+2)) cc "bits" bits hnc
  rw [rsEnsuresW]
  simp only [writerCells_tensor]
  rw [cellsEq_ketE_stride shDefs (F+(bits+2)) cc _ _ 0 1 bits (revN bits jv)
        (wires_range2 shDefs _ cc _ _ 0 bits (valN_lit _ _ _ _) (by rw [Nat.zero_add]; exact hn))
        (valN_toN (sh_rev_value F cc (.var "bits") (.var "v") bits jv hn1
          (valN_var _ _ _ _ _ hvc))),
      cellsEq_ketE_stride shDefs (F+(bits+2)) cc _ _ (3*bits+3) 1 bits (revN bits ju)
        (wires_range2 shDefs _ cc _ _ (3*bits+3) bits
          (valN_add _ _ _ _ _ (3*bits) 3
            (valN_mul _ _ _ _ _ 3 bits (valN_lit _ _ _ _) hn) (valN_lit _ _ _ _))
          (by
            rw [show 3*bits+3+bits = 4*bits+3 from by omega]
            exact valN_add _ _ _ _ _ (4*bits) 3
              (valN_mul _ _ _ _ _ 4 bits (valN_lit _ _ _ _) hn) (valN_lit _ _ _ _)))
        (valN_toN (sh_rev_value F cc (.var "bits") (.var "u") bits ju hn1
          (valN_var _ _ _ _ _ huc)))]
  rfl

/-- cells shifted up by `off`. -/
def shiftCells (off : Nat) (L : List (Nat × Bool)) : List (Nat × Bool) :=
  L.map (fun p => (off + p.1, p.2))

theorem mem_shiftCells (off : Nat) (L : List (Nat × Bool)) (p : Nat × Bool) :
    p ∈ shiftCells off L ↔ ∃ q ∈ L, (off + q.1, q.2) = p := by
  simp only [shiftCells, List.mem_map]

/-- the middle layout: `modMulInPlace`'s cells shifted up by `bits`, zeros on `[0, bits)`. -/
def midCells (bits acc u : Nat) : List (Nat × Bool) :=
  shiftCells bits (mmCells bits acc u) ++ (List.range bits).map (fun i => (i, false))

theorem mem_midCells (bits acc u : Nat) (p : Nat × Bool) :
    p ∈ midCells bits acc u ↔
      (∃ q ∈ mmCells bits acc u, (bits + q.1, q.2) = p) ∨ (∃ i, i < bits ∧ (i, false) = p) := by
  simp only [midCells, shiftCells, List.mem_append, List.mem_map, List.mem_range]

/-- `mmCells bits 0 u` by VALUE: zeros below `2·bits+3`, then `u`'s bits. -/
theorem mem_mmCells_zero (bits u w : Nat) (b : Bool) :
    (w, b) ∈ mmCells bits 0 u ↔
      (w < 2*bits+3 ∧ b = false) ∨ (∃ i, i < bits ∧ w = 2*bits+3+i ∧ b = Nat.testBit u i) := by
  simp only [mem_mmCells, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩)
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inl ⟨by omega, by rw [← h2, Nat.zero_testBit]⟩
    · exact Or.inl ⟨by omega, h2.symm⟩
    · exact Or.inr ⟨i, hi, by omega, h2.symm⟩
  · rintro (⟨hw, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · by_cases h0 : w = 0
      · subst h0; exact Or.inl ⟨rfl, rfl⟩
      by_cases h1 : w = 1
      · subst h1; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      by_cases h2 : w = 2
      · subst h2; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      by_cases hodd : w % 2 = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(w-3)/2, by omega, by omega, Nat.zero_testBit _⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(w-4)/2, by omega, by omega, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, by omega, rfl⟩))))

/-- `midCells bits 0 u` by VALUE: zeros below `3·bits+3`, then `u`'s bits. -/
theorem mem_midCells_zero (bits u w : Nat) (b : Bool) :
    (w, b) ∈ midCells bits 0 u ↔
      (w < 3*bits+3 ∧ b = false) ∨ (∃ i, i < bits ∧ w = 3*bits+3+i ∧ b = Nat.testBit u i) := by
  rw [mem_midCells]
  constructor
  · rintro (⟨⟨w', b'⟩, hq, hqe⟩ | ⟨i, hi, hie⟩)
    · simp only [Prod.mk.injEq] at hqe
      obtain ⟨rfl, rfl⟩ := hqe
      rcases (mem_mmCells_zero bits u w' b').mp hq with ⟨hw, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · exact Or.inl ⟨by omega, rfl⟩
      · exact Or.inr ⟨i, hi, by omega, rfl⟩
    · simp only [Prod.mk.injEq] at hie
      obtain ⟨rfl, rfl⟩ := hie
      exact Or.inl ⟨by omega, rfl⟩
  · rintro (⟨hw, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · by_cases hlo : w < bits
      · exact Or.inr ⟨w, hlo, rfl⟩
      · exact Or.inl ⟨(w - bits, false),
          (mem_mmCells_zero bits u _ _).mpr (Or.inl ⟨by omega, rfl⟩),
          by show (bits + (w - bits), false) = (w, false); congr 1; omega⟩
    · exact Or.inl ⟨(2*bits+3+i, Nat.testBit u i),
        (mem_mmCells_zero bits u _ _).mpr (Or.inr ⟨i, hi, rfl, rfl⟩),
        by show (bits + (2*bits+3+i), Nat.testBit u i) = (3*bits+3+i, Nat.testBit u i); congr 1; omega⟩

theorem midCells_dim (bits acc u dim : Nat) (hdim : 4*bits+3 ≤ dim) :
    ∀ p ∈ midCells bits acc u, p.1 < dim := by
  intro p hp
  rcases (mem_midCells bits acc u p).mp hp with ⟨q, hq, rfl⟩ | ⟨i, hi, rfl⟩
  · have := mmCells_dim bits acc u (3*bits+3) (le_refl _) q hq
    show bits + q.1 < dim; omega
  · show i < dim; omega

/-! ## §4  THE LINKS — each call from its callee's row -/

/-- ★★★ the FIRST `encodeAdapter(bits)` call, BY THE `encodeAdapter` ROW (`encodeAdapter_correct`,
    a leaf proved from its parse): callee binders `u := rev(bits, ju)`, `v := 0`; the data register
    `rev(bits, ju)` moves to the top register as `ju`, and zeros come down. -/
theorem encodeAdapter_link_in (F : Nat) (cc : Ctx) (dim bits ju : Nat)
    (hb1 : 1 ≤ bits) (hdim : 4*bits + 3 ≤ dim) :
    CellStep dim (gateCom dim (encode_to_mult_adapter bits))
      (mcpCellL bits ju) (midCells bits 0 ju) := by
  set ccK := cc.withVar "bits" ((bits : Nat) : ℂ) with hccK
  have hncK : ccK.lookupVar "bits" = (bits : ℂ) := by rw [hccK]; rfl
  have hwtA : Gate.WellTyped dim (encode_to_mult_adapter bits) :=
    encode_to_mult_adapter_wellTyped_tight bits dim hb1 hdim
  have hpairA := IsPairChannel.gateCom dim _ hwtA
  have hrow := encodeAdapter_correct F ccK dim bits hncK hb1 hdim
  rw [adapterCom_eq_gateCom] at hrow
  have hm := specTriple_meets
    (wpre := rsAssumesW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)))
    (wpost := rsEnsuresW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)) (.var "bits"))
    encodeAdapter_assumes rfl rfl encodeAdapter_ensures rfl rfl hpairA hrow
  rw [encodeAdapter_binders] at hm
  have hu' : revN bits ju < toN (SExpr.evalF shDefs (F+(bits+2)) ccK
      (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hncK))]
    exact QftInv.revN_lt bits ju
  have hv' : 0 < toN (SExpr.evalF shDefs (F+(bits+2)) (ccK.withVar "u" ((revN bits ju : Nat) : ℂ))
      (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hncK)))]
    exact Nat.two_pow_pos bits
  set cc3 := (ccK.withVar "u" ((revN bits ju : Nat) : ℂ)).withVar "v" ((0 : Nat) : ℂ) with hcc3
  have hnc3 : cc3.lookupVar "bits" = (bits : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hncK
  have huc3 : cc3.lookupVar "u" = ((revN bits ju : Nat) : ℂ) := by
    rw [hcc3]; simp [Ctx.withVar, Ctx.lookupVar]
  have hvc3 : cc3.lookupVar "v" = ((0 : Nat) : ℂ) := by rw [hcc3]; rfl
  have hm' : (∀ p ∈ writerCells shDefs (F+(bits+2)) cc3 (rsEnsuresW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)) (.var "bits")), p.1 < dim) →
      ∀ p ∈ writerCells shDefs (F+(bits+2)) cc3 (rsEnsuresW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)) (.var "bits")),
        Gate.applyNat (encode_to_mult_adapter bits)
          (basisOf shDefs (F+(bits+2)) cc3 (rsAssumesW (.lit 0) (.var "bits")
            (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
            (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3))) (fun _ => false)) p.1 = p.2 :=
    hm (revN bits ju) hu' 0 hv'
  have hAc := rs_cells_assumes (F+(bits+2)) cc3 bits (revN bits ju) 0 hnc3 huc3 hvc3
  have hEc := rs_cells_ensures F cc3 bits (revN bits ju) 0 hnc3 huc3 hvc3
  rw [hEc] at hm'
  have hm'' := hm' (rsCells_dim bits _ _ dim hdim)
  refine CellStep.ofCallCells _ _ hpairA (W1 bits) (adapter_local bits)
    (mcpCellL bits ju) (midCells bits 0 ju)
    (rsCells bits (revN bits ju) 0) (rsCells bits (revN bits 0) (revN bits (revN bits ju)))
    (basisOf shDefs (F+(bits+2)) cc3 (rsAssumesW (.lit 0) (.var "bits")
      (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
      (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3))) (fun _ => false))
    (mcpCellL_dim bits ju dim hdim) (midCells_dim bits 0 ju dim hdim) ?_ ?_ ?_ hm'' ?_ ?_
  · -- the window is covered by the callee's pre-cells
    intro q hq
    have hq' : q < bits ∨ (3*bits+3 ≤ q ∧ q < 4*bits+3) := hq
    rcases hq' with hlo | ⟨hhi, hhi'⟩
    · exact ⟨(0 + 1*q, Nat.testBit (revN bits ju) q),
        (mem_rsCells bits _ _ _).mpr (Or.inl ⟨q, hlo, rfl⟩), by show 0 + 1*q = q; omega⟩
    · exact ⟨((3*bits+3) + 1*(q - (3*bits+3)), Nat.testBit 0 (q - (3*bits+3))),
        (mem_rsCells bits _ _ _).mpr (Or.inr ⟨q - (3*bits+3), by omega, rfl⟩),
        by show (3*bits+3) + 1*(q - (3*bits+3)) = q; omega⟩
  · -- the callee's pre-cells are among the caller's
    intro p hp
    rcases (mem_rsCells bits _ _ p).mp hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact (mem_mcpCellL bits ju _).mpr (Or.inl ⟨i, hi, rfl⟩)
    · exact (mem_mcpCellL bits ju _).mpr
        (Or.inr ⟨2*bits+3+i, by omega, by rw [Nat.zero_testBit]; congr 1; omega⟩)
  · -- the callee's pre-assignment meets its pre-cells
    rw [← hAc]
    exact basisOf_meets shDefs (F+(bits+2)) cc3 _ rfl
      (by rw [hAc]; exact rsCells_consistent bits _ _) (fun _ => false)
  · -- inside the window, the caller's post-cells are the callee's
    rintro ⟨w, b⟩ hp hw
    have hw' : w < bits ∨ (3*bits+3 ≤ w ∧ w < 4*bits+3) := hw
    rcases (mem_midCells_zero bits ju w b).mp hp with ⟨hwl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact (mem_rsCells bits _ _ _).mpr
        (Or.inl ⟨w, by omega, by rw [testBit_revN_zero bits w (by omega)]; congr 1; omega⟩)
    · exact (mem_rsCells bits _ _ _).mpr
        (Or.inr ⟨i, hi, by rw [testBit_revN_revN bits ju i hi]; congr 1; omega⟩)
  · -- outside the window, the caller's post-cells ride from the pre-cells
    rintro ⟨w, b⟩ hp hnw
    have hnw' : ¬ (w < bits ∨ (3*bits+3 ≤ w ∧ w < 4*bits+3)) := hnw
    rcases (mem_midCells_zero bits ju w b).mp hp with ⟨hwl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact (mem_mcpCellL bits ju _).mpr (Or.inr ⟨w - bits, by omega, by congr 1; omega⟩)
    · exact absurd (Or.inr ⟨by omega, by omega⟩) hnw'

/-- ★★★ the `modMulInPlace(bits,N,a,ainv) @ shift(bits)` call, BY THE `modMulInPlace` ROW
    (`modMulInPlace_from_chain`) TRANSPORTED BY `bits`: the callee's cells are `midCells`'s upper
    part, its assignment is `q ↦ g0 (q − bits)`, and `applyNat_shift_on_shifted` relates the two
    actions.  Stated for ANY pair channel with the shifted action. -/
theorem modMulInPlace_link_shifted (F : Nat) (cc : Ctx) (dim bits N a ainv ju : Nat)
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hinv0 : 0 < ainv) (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1)
    (hdim : 4*bits + 3 ≤ dim) (hnp : ∀ j, N ≠ 2^j) (hju : ju < N)
    (C2 : BaseCom dim)
    (h2 : IsPairChannel dim C2 (Gate.applyNat (modmult_inplace_shifted bits N a ainv))) :
    CellStep dim C2 (midCells bits 0 ju) (midCells bits 0 ((a * ju) % N)) := by
  -- the callee's own context: `modMulInPlace(bits, N, a, ainv)`
  set ccK := ((cc.withVar "bits" ((bits : Nat) : ℂ)).withVar "N" ((N : Nat) : ℂ)).withVar "a"
    ((a : Nat) : ℂ) with hccK
  have hncK : ccK.lookupVar "bits" = (bits : ℂ) := by
    rw [hccK]; simp [Ctx.withVar, Ctx.lookupVar]
  have hNcK : ccK.lookupVar "N" = (N : ℂ) := by
    rw [hccK]; simp [Ctx.withVar, Ctx.lookupVar]
  have hacK : ccK.lookupVar "a" = (a : ℂ) := by rw [hccK]; rfl
  have hwtI : Gate.WellTyped dim (modmult_inplace_candidate bits N a ainv) :=
    modmult_inplace_candidate_wellTyped_tight bits N a ainv dim hb1 (by omega)
  have hpairI : IsPairChannel dim (inPlaceCom dim bits N a ainv)
      (Gate.applyNat (modmult_inplace_candidate bits N a ainv)) := by
    rw [inPlaceCom_eq_gateCom]; exact IsPairChannel.gateCom dim _ hwtI
  have hm := specTriple_meets (wpre := mcW0 (.var "u"))
    (wpost := mcW0 (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N")))
    modMulInPlace_assumes rfl rfl modMulInPlace_ensures rfl rfl hpairI
    (modMulInPlace_from_chain F ccK dim bits N a ainv hncK hNcK hacK hb1 hN0 h2N hinv0 hle hinv
      hdim hnp)
  rw [modMulInPlace_binders] at hm
  have hju' : ju < toN (SExpr.evalF shDefs F ccK (SExpr.var "N")) := by
    rw [valN_toN (valN_var _ _ _ _ _ hNcK)]; exact hju
  set cc3 := ccK.withVar "u" ((ju : Nat) : ℂ) with hcc3
  have hnc3 : cc3.lookupVar "bits" = (bits : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hncK
  have hNc3 : cc3.lookupVar "N" = (N : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hNcK
  have hac3 : cc3.lookupVar "a" = (a : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hacK
  have huc3 : cc3.lookupVar "u" = ((ju : Nat) : ℂ) := by rw [hcc3]; rfl
  have hm' : (∀ p ∈ writerCells shDefs F cc3
        (mcW0 (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))), p.1 < dim) →
      ∀ p ∈ writerCells shDefs F cc3
        (mcW0 (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))),
        Gate.applyNat (modmult_inplace_candidate bits N a ainv)
          (basisOf shDefs F cc3 (mcW0 (.var "u")) (fun _ => false)) p.1 = p.2 :=
    hm ju hju'
  have hAc := mm0_cells F cc3 bits ju (.var "u")
    (valN_toN (valN_var shDefs F cc3 "u" ju huc3)) hnc3 hb1
  have hEc := mm0_cells F cc3 bits ((a * ju) % N) _
    (valN_toN (valN_mod _ _ _ _ _ (a*ju) N
      (valN_mul _ _ _ _ _ a ju (valN_var _ _ _ _ _ hac3) (valN_var _ _ _ _ _ huc3))
      (valN_var _ _ _ _ _ hNc3) hN0)) hnc3 hb1
  rw [hEc] at hm'
  have hm'' := hm' (mmCells_dim bits 0 ((a * ju) % N) dim (by omega))
  -- the callee's pre-assignment meets its (unshifted) pre-cells
  have hg0 : ∀ p ∈ mmCells bits 0 ju,
      basisOf shDefs F cc3 (mcW0 (.var "u")) (fun _ => false) p.1 = p.2 := by
    rw [← hAc]
    exact basisOf_meets shDefs F cc3 (mcW0 (.var "u")) rfl
      (by rw [hAc]; exact mmCells_consistent bits 0 ju) (fun _ => false)
  refine CellStep.ofCallCells C2 _ h2 (W2 bits) (shifted_local bits N a ainv hb1)
    (midCells bits 0 ju) (midCells bits 0 ((a * ju) % N))
    (shiftCells bits (mmCells bits 0 ju)) (shiftCells bits (mmCells bits 0 ((a * ju) % N)))
    (fun q => basisOf shDefs F cc3 (mcW0 (.var "u")) (fun _ => false) (q - bits))
    (midCells_dim bits 0 ju dim hdim) (midCells_dim bits 0 _ dim hdim) ?_ ?_ ?_ ?_ ?_ ?_
  · -- the window is covered by the shifted pre-cells
    intro q hq
    have hq' : bits ≤ q ∧ q < 4*bits+3 := hq
    obtain ⟨p, hp, hpq⟩ := mmCells_covers bits 0 ju (q - bits) (by omega)
    exact ⟨(bits + p.1, p.2), (mem_shiftCells _ _ _).mpr ⟨p, hp, rfl⟩,
      by show bits + p.1 = q; omega⟩
  · -- the shifted pre-cells are among the caller's
    intro p hp
    show p ∈ shiftCells bits (mmCells bits 0 ju) ++ _
    exact List.mem_append_left _ hp
  · -- the shifted assignment meets the shifted pre-cells
    intro p hp
    obtain ⟨q, hq, rfl⟩ := (mem_shiftCells _ _ _).mp hp
    show basisOf shDefs F cc3 (mcW0 (.var "u")) (fun _ => false) (bits + q.1 - bits) = q.2
    rw [Nat.add_sub_cancel_left]
    exact hg0 q hq
  · -- ★ the shift arrow: the shifted action on the shifted assignment meets the shifted post-cells
    intro p hp
    obtain ⟨q, hq, rfl⟩ := (mem_shiftCells _ _ _).mp hp
    show Gate.applyNat (Gate.shift bits (modmult_inplace_candidate bits N a ainv))
      (fun r => basisOf shDefs F cc3 (mcW0 (.var "u")) (fun _ => false) (r - bits)) (bits + q.1)
      = q.2
    rw [applyNat_shift_on_shifted]
    exact hm'' q hq
  · -- inside the window, the caller's post-cells are the shifted callee's
    intro p hp hw
    rcases (mem_midCells bits 0 _ p).mp hp with ⟨q, hq, rfl⟩ | ⟨i, hi, rfl⟩
    · exact (mem_shiftCells _ _ _).mpr ⟨q, hq, rfl⟩
    · exact absurd (hw.1 : bits ≤ i) (by omega)
  · -- outside the window (the low zeros), the post-cells ride from the pre-cells
    intro p hp hnw
    rcases (mem_midCells bits 0 _ p).mp hp with ⟨q, hq, rfl⟩ | ⟨i, hi, rfl⟩
    · exfalso
      have := mmCells_dim bits 0 _ (3*bits+3) (le_refl _) q hq
      exact hnw ⟨Nat.le_add_right _ _, by show bits + q.1 < 4*bits+3; omega⟩
    · exact (mem_midCells bits 0 ju _).mpr (Or.inr ⟨i, hi, rfl⟩)

/-- ★★★ the SECOND `encodeAdapter(bits)` call, BY THE `encodeAdapter` ROW: callee binders
    `u := 0`, `v := x`; the top register `x` comes down reversed, zeros go up. -/
theorem encodeAdapter_link_out (F : Nat) (cc : Ctx) (dim bits x : Nat)
    (hb1 : 1 ≤ bits) (hdim : 4*bits + 3 ≤ dim) (hx : x < 2^bits) :
    CellStep dim (gateCom dim (encode_to_mult_adapter bits))
      (midCells bits 0 x) (mcpCellL bits x) := by
  set ccK := cc.withVar "bits" ((bits : Nat) : ℂ) with hccK
  have hncK : ccK.lookupVar "bits" = (bits : ℂ) := by rw [hccK]; rfl
  have hwtA : Gate.WellTyped dim (encode_to_mult_adapter bits) :=
    encode_to_mult_adapter_wellTyped_tight bits dim hb1 hdim
  have hpairA := IsPairChannel.gateCom dim _ hwtA
  have hrow := encodeAdapter_correct F ccK dim bits hncK hb1 hdim
  rw [adapterCom_eq_gateCom] at hrow
  have hm := specTriple_meets
    (wpre := rsAssumesW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)))
    (wpost := rsEnsuresW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)) (.var "bits"))
    encodeAdapter_assumes rfl rfl encodeAdapter_ensures rfl rfl hpairA hrow
  rw [encodeAdapter_binders] at hm
  have hu' : 0 < toN (SExpr.evalF shDefs (F+(bits+2)) ccK
      (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hncK))]
    exact Nat.two_pow_pos bits
  have hv' : x < toN (SExpr.evalF shDefs (F+(bits+2)) (ccK.withVar "u" ((0 : Nat) : ℂ))
      (SExpr.pow (.lit 2) (.var "bits"))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hncK)))]
    exact hx
  set cc3 := (ccK.withVar "u" ((0 : Nat) : ℂ)).withVar "v" ((x : Nat) : ℂ) with hcc3
  have hnc3 : cc3.lookupVar "bits" = (bits : ℂ) := by
    rw [hcc3]; simpa [Ctx.withVar, Ctx.lookupVar] using hncK
  have huc3 : cc3.lookupVar "u" = ((0 : Nat) : ℂ) := by
    rw [hcc3]; simp [Ctx.withVar, Ctx.lookupVar]
  have hvc3 : cc3.lookupVar "v" = ((x : Nat) : ℂ) := by rw [hcc3]; rfl
  have hm' : (∀ p ∈ writerCells shDefs (F+(bits+2)) cc3 (rsEnsuresW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)) (.var "bits")), p.1 < dim) →
      ∀ p ∈ writerCells shDefs (F+(bits+2)) cc3 (rsEnsuresW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)) (.var "bits")),
        Gate.applyNat (encode_to_mult_adapter bits)
          (basisOf shDefs (F+(bits+2)) cc3 (rsAssumesW (.lit 0) (.var "bits")
            (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
            (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3))) (fun _ => false)) p.1 = p.2 :=
    hm 0 hu' x hv'
  have hAc := rs_cells_assumes (F+(bits+2)) cc3 bits 0 x hnc3 huc3 hvc3
  have hEc := rs_cells_ensures F cc3 bits 0 x hnc3 huc3 hvc3
  rw [hEc] at hm'
  have hm'' := hm' (rsCells_dim bits _ _ dim hdim)
  refine CellStep.ofCallCells _ _ hpairA (W1 bits) (adapter_local bits)
    (midCells bits 0 x) (mcpCellL bits x)
    (rsCells bits 0 x) (rsCells bits (revN bits x) (revN bits 0))
    (basisOf shDefs (F+(bits+2)) cc3 (rsAssumesW (.lit 0) (.var "bits")
      (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
      (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3))) (fun _ => false))
    (midCells_dim bits 0 x dim hdim) (mcpCellL_dim bits x dim hdim) ?_ ?_ ?_ hm'' ?_ ?_
  · -- the window is covered by the callee's pre-cells
    intro q hq
    have hq' : q < bits ∨ (3*bits+3 ≤ q ∧ q < 4*bits+3) := hq
    rcases hq' with hlo | ⟨hhi, hhi'⟩
    · exact ⟨(0 + 1*q, Nat.testBit 0 q),
        (mem_rsCells bits _ _ _).mpr (Or.inl ⟨q, hlo, rfl⟩), by show 0 + 1*q = q; omega⟩
    · exact ⟨((3*bits+3) + 1*(q - (3*bits+3)), Nat.testBit x (q - (3*bits+3))),
        (mem_rsCells bits _ _ _).mpr (Or.inr ⟨q - (3*bits+3), by omega, rfl⟩),
        by show (3*bits+3) + 1*(q - (3*bits+3)) = q; omega⟩
  · -- the callee's pre-cells are among the caller's
    intro p hp
    rcases (mem_rsCells bits _ _ p).mp hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact (mem_midCells_zero bits x _ _).mpr (Or.inl ⟨by omega, Nat.zero_testBit i⟩)
    · exact (mem_midCells_zero bits x _ _).mpr (Or.inr ⟨i, hi, by omega, rfl⟩)
  · -- the callee's pre-assignment meets its pre-cells
    rw [← hAc]
    exact basisOf_meets shDefs (F+(bits+2)) cc3 _ rfl
      (by rw [hAc]; exact rsCells_consistent bits _ _) (fun _ => false)
  · -- inside the window, the caller's post-cells are the callee's
    rintro ⟨w, b⟩ hp hw
    have hw' : w < bits ∨ (3*bits+3 ≤ w ∧ w < 4*bits+3) := hw
    rcases (mem_mcpCellL bits x _).mp hp with ⟨i, hi, hie⟩ | ⟨i, hi, hie⟩
    · exact (mem_rsCells bits _ _ _).mpr (Or.inl ⟨i, hi, hie⟩)
    · simp only [Prod.mk.injEq] at hie
      obtain ⟨rfl, rfl⟩ := hie
      exact (mem_rsCells bits _ _ _).mpr
        (Or.inr ⟨i - (2*bits+3), by omega,
          by rw [testBit_revN_zero bits _ (by omega)]; congr 1; omega⟩)
  · -- outside the window (the middle zeros), the post-cells ride from the pre-cells
    rintro ⟨w, b⟩ hp hnw
    have hnw' : ¬ (w < bits ∨ (3*bits+3 ≤ w ∧ w < 4*bits+3)) := hnw
    rcases (mem_mcpCellL bits x _).mp hp with ⟨i, hi, hie⟩ | ⟨i, hi, hie⟩
    · simp only [Prod.mk.injEq] at hie
      obtain ⟨rfl, rfl⟩ := hie
      exact absurd (Or.inl (by omega)) hnw'
    · simp only [Prod.mk.injEq] at hie
      obtain ⟨rfl, rfl⟩ := hie
      exact (mem_midCells_zero bits x _ _).mpr (Or.inl ⟨by omega, rfl⟩)

/-! ## §5  THE CHAINED ROW -/

/-- ★★★★★★ **THE SIXTH LINK.**  The `modMulMCP` row for
    `adapter ⨾ C2 ⨾ adapter`, for ANY `C2` that is a pair channel with the shifted callee's action
    — from the `encodeAdapter` row (twice) and the `modMulInPlace` row (transported by `bits`). -/
theorem modMulMCP_from_chain_pieces (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hinv0 : 0 < ainv) (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1)
    (hdim : 4*bits + 3 ≤ dim) (hnp : ∀ j, N ≠ 2^j)
    (C2 : BaseCom dim)
    (h2 : IsPairChannel dim C2 (Gate.applyNat (modmult_inplace_shifted bits N a ainv))) :
    specTriple shModMulMCPReq shDefs (F+(bits+2)) c dim
      (Com.useq (gateCom dim (encode_to_mult_adapter bits))
        (Com.useq C2 (gateCom dim (encode_to_mult_adapter bits)))) := by
  refine specTriple_of_cellStep (wpre := mcpWv (.var "u"))
    (wpost := mcpWv (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N")))
    modMulMCP_assumes rfl rfl modMulMCP_ensures rfl rfl ?_
  rw [modMulMCP_binders]
  intro ju hju
  set cc := c.withVar "u" ((ju : Nat) : ℂ) with hccx
  have hnc' : cc.lookupVar "bits" = (bits : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hNc' : cc.lookupVar "N" = (N : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc
  have hac' : cc.lookupVar "a" = (a : ℂ) := by
    rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hac
  have huc' : cc.lookupVar "u" = ((ju : Nat) : ℂ) := by rw [hccx]; rfl
  have hjuN : ju < N := by
    rwa [valN_toN (valN_var shDefs (F+(bits+2)) c "N" N hNc)] at hju
  have hens : SExpr.evalF shDefs (F+(bits+1)) cc
      (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N")) = (((a * ju) % N : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ (a*ju) N
      (valN_mul _ _ _ _ _ a ju (valN_var _ _ _ _ _ hac') (valN_var _ _ _ _ _ huc'))
      (valN_var _ _ _ _ _ hNc') hN0
  show (∀ p ∈ writerCells shDefs (F+(bits+2)) cc (mcpWv (.var "u")), p.1 < dim)
    ∧ Consistent (writerCells shDefs (F+(bits+2)) cc (mcpWv (.var "u")))
    ∧ CellStep dim _ (writerCells shDefs (F+(bits+2)) cc (mcpWv (.var "u")))
        (writerCells shDefs (F+(bits+2)) cc
          (mcpWv (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))))
  rw [mcp_cells F cc bits ju (.var "u") (valN_var shDefs (F+(bits+1)) cc "u" ju huc') hnc',
      mcp_cells F cc bits ((a * ju) % N) _ hens hnc']
  have hx2 : (a * ju) % N < 2^bits := by
    have := Nat.mod_lt (a * ju) hN0
    omega
  refine ⟨mcpCellL_dim bits ju dim hdim, mcpCellL_consistent bits ju, ?_⟩
  exact CellStep.seq (encodeAdapter_link_in F cc dim bits ju hb1 hdim)
    (CellStep.seq
      (modMulInPlace_link_shifted F cc dim bits N a ainv ju hb1 hN0 h2N hinv0 hle hinv hdim hnp
        hjuN C2 h2)
      (encodeAdapter_link_out F cc dim bits ((a * ju) % N) hb1 hdim hx2))

/-! ## §6  the two specialisations -/

/-- ★★★★★★ the `modMulMCP` row for `gateCom dim (modmult_MCP_gate bits N a ainv)` — the
    arithmetic-layer gate — from the chain. -/
theorem modMulMCP_from_chain_gate (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hinv0 : 0 < ainv) (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1)
    (hdim : 4*bits + 3 ≤ dim) (hnp : ∀ j, N ≠ 2^j) :
    specTriple shModMulMCPReq shDefs (F+(bits+2)) c dim
      (gateCom dim (modmult_MCP_gate bits N a ainv)) := by
  have hwtS : Gate.WellTyped dim (modmult_inplace_shifted bits N a ainv) :=
    gate_wellTyped_mono (dim := bits + (3*bits+3))
      (Gate.shift_wellTyped
        (modmult_inplace_candidate_wellTyped_tight bits N a ainv (3*bits+3) hb1 (le_refl _)))
      (by omega)
  show specTriple shModMulMCPReq shDefs (F+(bits+2)) c dim
    (Com.useq (gateCom dim (encode_to_mult_adapter bits))
      (Com.useq (gateCom dim (modmult_inplace_shifted bits N a ainv))
        (gateCom dim (encode_to_mult_adapter bits))))
  exact modMulMCP_from_chain_pieces F c dim bits N a ainv hnc hNc hac hb1 hN0 h2N hinv0 hle hinv
    hdim hnp _ (IsPairChannel.gateCom dim _ hwtS)

/-- ★★★★★★ the same statement as `modMulMCP_correct` — the corpus lowering of the parsed
    `modMulMCP` body — proved from the chain.  The lowering is destructured exactly as
    `modMulMCP_channel` does; the `@ shift(bits)` embed becomes a pair channel by
    `IsPairChannel.ofStraightLine`.  ⚠ carries `hnp`, which `modMulMCP_correct` does not need. -/
theorem modMulMCP_from_chain (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hd : 0 < dim) (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hinv0 : 0 < ainv) (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1)
    (hdim : 4*bits + 3 ≤ dim) (hnp : ∀ j, N ≠ 2^j)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+27) env
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shModMulMCPReq shDefs (F+(bits+2)) c dim Cm := by
  have hwtI : Gate.WellTyped dim (gateShift (0 + bits)
      (modmult_inplace_candidate bits N a ainv)) := by
    rw [gateShift_eq_shift, Nat.zero_add]
    refine gate_wellTyped_mono (dim := bits + (3*bits+3)) ?_ (by omega)
    exact Gate.shift_wellTyped
      (modmult_inplace_candidate_wellTyped_tight bits N a ainv (3*bits+3) hb1 (le_refl _))
  obtain ⟨e', he'⟩ : ∃ e', (FormalRV.QParam.elabAt shGadgets [] (G+24) env
      (Circ.call "modMulInPlace"
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)).toBaseCom [] dim venv (0 + bits) = some e' :=
    Option.isSome_iff_exists.mp
      (straightLine_lowers dim [] _ (modMulInPlace_straightLine bits N a ainv G env) venv
        (0 + bits) _ (modMulInPlace_toGate bits N a ainv G env venv))
  have hE : (Circ.embed (GExpr.lit bits)
      (FormalRV.QParam.elabAt shGadgets [] (G+24) env
        (Circ.call "modMulInPlace"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM))).toBaseCom [] dim venv 0 = some e' := he'
  have hCm : Cm = Com.useq (gateCom dim (encode_to_mult_adapter bits))
      (Com.useq e' (gateCom dim (encode_to_mult_adapter bits))) := by
    have hC' : (Circ.seq
        (FormalRV.QParam.elabAt shGadgets [] (G+14+11) env
          (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM))
        (Circ.seq
          (Circ.embed (GExpr.lit bits)
            (FormalRV.QParam.elabAt shGadgets [] (G+24) env
              (Circ.call "modMulInPlace"
                [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
                MapExpr.idM)))
          (FormalRV.QParam.elabAt shGadgets [] (G+13+11) env
            (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)))).toBaseCom
              [] dim venv 0 = some Cm := hC2
    rw [toBaseCom_seq [] venv 0 _ _ _ _ (encodeAdapter_lower_gate dim bits (G+14) env venv)
          (toBaseCom_seq [] venv 0 _ _ _ _ hE
            (encodeAdapter_lower_gate dim bits (G+13) env venv))] at hC'
    exact (Option.some.inj hC').symm
  subst hCm
  have h2 := IsPairChannel.ofStraightLine dim hd _
    (modMulInPlace_straightLine bits N a ainv G env) venv (0 + bits) _
    (modMulInPlace_toGate bits N a ainv G env venv) hwtI e' he'
  rw [gateShift_eq_shift, Nat.zero_add] at h2
  exact modMulMCP_from_chain_pieces F c dim bits N a ainv hnc hNc hac hb1 hN0 h2N hinv0 hle hinv
    hdim hnp e' h2

#verify_clean FormalRV.QParamSpec.CorpusShor.testBit_revN_revN
#verify_clean FormalRV.QParamSpec.CorpusShor.testBit_revN_zero
-- ★ `WindowLocal.ofGIn` moved to `QParamSpec/GateLocality.lean`; it is `#verify_clean`d there.
#verify_clean FormalRV.QParamSpec.CorpusShor.gWithin_shift
#verify_clean FormalRV.QParamSpec.CorpusShor.revSwapAux_gIn
#verify_clean FormalRV.QParamSpec.CorpusShor.adapter_local
#verify_clean FormalRV.QParamSpec.CorpusShor.shifted_local
#verify_clean FormalRV.QParamSpec.CorpusShor.applyNat_shift_on_shifted
#verify_clean FormalRV.QParamSpec.CorpusShor.adapterCom_eq_gateCom
#verify_clean FormalRV.QParamSpec.CorpusShor.IsPairChannel.ofStraightLine
#verify_clean FormalRV.QParamSpec.CorpusShor.mcpCellL_dim
#verify_clean FormalRV.QParamSpec.CorpusShor.mcpCellL_consistent
#verify_clean FormalRV.QParamSpec.CorpusShor.mcp_cells
#verify_clean FormalRV.QParamSpec.CorpusShor.rsCells_dim
#verify_clean FormalRV.QParamSpec.CorpusShor.rsCells_consistent
#verify_clean FormalRV.QParamSpec.CorpusShor.rs_cells_assumes
#verify_clean FormalRV.QParamSpec.CorpusShor.rs_cells_ensures
#verify_clean FormalRV.QParamSpec.CorpusShor.mem_mmCells_zero
#verify_clean FormalRV.QParamSpec.CorpusShor.mem_midCells_zero
#verify_clean FormalRV.QParamSpec.CorpusShor.midCells_dim
#verify_clean FormalRV.QParamSpec.CorpusShor.encodeAdapter_link_in
#verify_clean FormalRV.QParamSpec.CorpusShor.modMulInPlace_link_shifted
#verify_clean FormalRV.QParamSpec.CorpusShor.encodeAdapter_link_out
#verify_clean FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain_pieces
#verify_clean FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain_gate
#verify_clean FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain

end FormalRV.QParamSpec.CorpusShor
