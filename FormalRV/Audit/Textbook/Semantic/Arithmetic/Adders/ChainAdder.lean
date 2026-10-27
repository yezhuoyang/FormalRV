/-
  FormalRV.Audit.Vanilla.ChainAdder —
  ★★★★★★★★ **ONE LINK, END TO END: `majChain ⨾ umaChainRev` IS THE `adder` ROW, BY THE SEQUENCE RULE.**

  ── WHAT THIS IS ─────────────────────────────────────────────────────────────
  The first CHAINED row of the corpus.  Two gadget specs parsed from `Shor.prog` —
  `majChain` and `umaChainRev` — each have a proved `specTriple` row (`Audit/Textbook/Proof.lean`,
  `majChain_correct` / `umaChainRev_correct`).  This file composes those two rows with
  `SpecTriple.seqBasisWriter` (`QParamSpec/SpecTripleSeqBasisWriter.lean`) and obtains the
  `adder` row for the SEQUENCED circuit — WITHOUT re-proving anything about the adder.

  ── WHY NOT `weakenPost` + `seqBlind` ────────────────────────────────────────
  The user-facing recipe (`SpecTripleConseq.lean`) says: weaken A's post to B's pre, then
  `seqBlind`.  Here the middle assertion already IS B's pre (`umaChainRev_assumes` is `rfl`), so
  `weakenPost` is not needed.  But `seqBlind` is UNUSABLE on this pair, and on every arithmetic
  pair in the corpus: its `hblind` asks the second command to be blind to the wires the middle
  forgets, and a BASIS-WRITER middle forgets nothing — it names every wire in the window — while
  the second command is a unitary that acts on exactly those wires.  `seqBlind` was built for a
  non-writer middle (a phase/Σ assertion); the arithmetic layer is writer-shaped throughout.
  `seqBasisWriter` is the rule for that shape, and its side condition `ChainFrame` is what this
  file discharges on the real artifact.

  ── THE SIDE CONDITION, DISCHARGED ───────────────────────────────────────────
  `ChainFrame` has three parts, all decided here from the PARSED bands:
    1. the middle writer's cells are in range           ← `hdim : B + 2n + 1 ≤ dim`;
    2. the post writer names only wires the middle names ← both are the window `[B, B+2n]`
                                                          (`mid_wires_iff`, `post_wires_sub`);
    3. `umaChainRev`'s circuit is a pair channel `(κ ≡ 1, π = applyNat)` reading only the window
                                                        ← `gateCom_pair` + the tree's `gWithin`
                                                          (`cuccaro_uma_chain_reverse_within`).
  Nothing is restated: the wires come from `wires_carryband/odd/even/top/carry`, which decode the
  `.prog` band expressions; the window bound comes from the prior design's locality lemma.

  ── THE CHECK AGAINST THE DIRECT ROW ─────────────────────────────────────────
  `adder_correct` proves the SAME block for `gateCom dim (cuccaro_n_bit_adder_full N B)`.  That
  circuit is `Com.useq (gateCom maj) (gateCom uma)` by `rfl` (`adder_circuit_is_chain`), so the
  chained row and the direct row are rows for the same `(block, circuit)` — two independent proofs
  of one obligation.  The chain uses only the two gadget rows; delete either and it breaks.  That is
  the sensitivity the factoring arrows were missing.

  Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.Vanilla.ChainAdder`
-/
import FormalRV.Audit.Textbook.Semantic.Composition.Proof
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo

/-! ## §1  the two writers, NAMED — as the parse states them (`majChain_ensures`, `adder_ensures`) -/

/-- the middle writer: `majChain`'s `ensures` = `umaChainRev`'s `assumes`.  ⚠ Copied from the
    PIN `majChain_ensures`, and `midW_is_pinned` below checks it is that pin, not a paraphrase. -/
def midW : Writer :=
  Writer.tensor
    (Writer.tensor
      (Writer.ketE (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])
        (Band.strided Space.q (.var "base")
          (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2)))
      (Writer.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"])
        (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
          (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
    (Writer.ketE (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])
      (Band.one Space.q (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n")))))

/-- the post writer: `umaChainRev`'s `ensures` = `adder`'s `ensures`. -/
def postW : Writer :=
  Writer.tensor
    (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
      (Writer.ketE (SExpr.mod (SExpr.add (.var "u") (.var "v")) (SExpr.pow (.lit 2) (.var "n")))
        (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
          (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
    (Writer.ketE (.var "u")
      (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
        (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
        (.lit 2)))

theorem midW_is_pinned : shMajChainReq.ensures = some { ket := .w midW } := majChain_ensures
theorem postW_is_pinned : shUmaChainRevReq.ensures = some { ket := .w postW } :=
  umaChainRev_ensures.trans adder_ensures

theorem midW_basis : isBasisWriter midW = true := rfl
theorem postW_basis : isBasisWriter postW = true := rfl

/-! ## §2  the wire sets, decoded from the parsed bands -/

/-- ★ the middle writer names EXACTLY the window `[B, B + 2n]`: even offsets are the carry band,
    odd offsets the `b` band, the top wire the final carry. -/
theorem mid_wires_iff (F : Nat) (cc : Ctx) (B N : Nat)
    (hb : SExpr.evalF shDefs F cc (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF shDefs F cc (SExpr.var "n") = (N : ℂ)) (q : Nat) :
    q ∈ Writer.wires shDefs F cc midW ↔ B ≤ q ∧ q ≤ B + 2*N := by
  simp only [midW, Writer.wires, wires_carryband shDefs F cc B N hb hn,
    wires_odd shDefs F cc B N hb hn, wires_top shDefs F cc B N hb hn,
    List.mem_append, List.mem_singleton, strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | rfl) <;> omega
  · rintro ⟨h1, h2⟩
    rcases Nat.even_or_odd' (q - B) with ⟨k, hk | hk⟩
    · by_cases hkN : k < N
      · exact Or.inl (Or.inl ⟨k, hkN, by omega⟩)
      · exact Or.inr (by omega)
    · exact Or.inl (Or.inr ⟨k, by omega, by omega⟩)

/-- the post writer names only wires inside the window `[B, B + 2n]`. -/
theorem post_wires_sub (F : Nat) (cc : Ctx) (B N : Nat)
    (hb : SExpr.evalF shDefs F cc (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF shDefs F cc (SExpr.var "n") = (N : ℂ)) (q : Nat)
    (hq : q ∈ Writer.wires shDefs F cc postW) : B ≤ q ∧ q ≤ B + 2*N := by
  simp only [postW, Writer.wires, wires_carry shDefs F cc B hb,
    wires_odd shDefs F cc B N hb hn, wires_even shDefs F cc B N hb hn,
    List.mem_append, List.mem_singleton, strideWires, List.mem_map, List.mem_range] at hq
  rcases hq with ((rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) <;> omega

/-- a cell's wire is one of the writer's wires (basis writers). -/
theorem cell_wire_mem (de : DefEnv) (F : Nat) (cc : Ctx) (w : Writer)
    (hw : isBasisWriter w = true) (p : Nat × Bool) (hp : p ∈ writerCells de F cc w) :
    p.1 ∈ Writer.wires de F cc w := by
  rw [← writerCells_map_fst de F cc w hw]
  exact List.mem_map_of_mem hp

/-! ## §3  ★★★★★★★★ THE CHAINED ROW -/

/-- ★★★★★★★★ **`majChain ⨾ umaChainRev` SATISFIES THE `adder` BLOCK** — by the sequence rule
    alone, from the two gadget rows.  Same hypotheses as the gadget rows. -/
theorem adder_from_chain (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple shAdderReq shDefs (F + (2*N+1)) c dim
      (Com.useq (gateCom dim (cuccaro_maj_chain N B))
        (gateCom dim (cuccaro_uma_chain_reverse N B))) := by
  have hwt : Gate.WellTyped dim (cuccaro_uma_chain_reverse N B) :=
    gate_wellTyped_mono
      ((cuccaro_adder_correct_full N B 0 0 (Nat.two_pow_pos N) (Nat.two_pow_pos N)).1).2 (by omega)
  refine SpecTriple.seqBasisWriter (B1 := shMajChainReq) (B2 := shUmaChainRevReq)
    (mid := { ket := .w midW }) (post := { ket := .w postW }) (wmid := midW) (wpost := postW)
    (adder_binders.trans majChain_binders.symm)
    (umaChainRev_binders.trans (adder_binders.trans majChain_binders.symm))
    majChain_assumes.symm
    umaChainRev_ensures.symm
    umaChainRev_assumes.symm
    midW_is_pinned rfl midW_basis
    postW_is_pinned rfl postW_basis
    ?_
    (majChain_correct F c dim N B hnc hbc hdim)
    (umaChainRev_correct F c dim N B hnc hbc hdim)
  -- the side condition, under the block's binders
  rw [majChain_binders]
  intro ju _ jv _
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hb : SExpr.evalF shDefs (F + (2*N+1)) cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : SExpr.evalF shDefs (F + (2*N+1)) cc (SExpr.var "n") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  refine ⟨?_, ?_, Gate.applyNat (cuccaro_uma_chain_reverse N B), fun _ _ => (1 : ℂ),
    fun f g => gateCom_pair dim _ hwt f g, fun _ => rfl, ?_⟩
  · -- (1) the middle's cells are in range
    intro p hp
    have := (mid_wires_iff _ cc B N hb hn p.1).1 (cell_wire_mem shDefs _ cc midW midW_basis p hp)
    omega
  · -- (2) the post names only wires the middle names
    intro p hp
    exact (mid_wires_iff _ cc B N hb hn p.1).2
      (post_wires_sub _ cc B N hb hn p.1 (cell_wire_mem shDefs _ cc postW postW_basis p hp))
  · -- (3) the second circuit reads only the window
    intro f f' hagree q hq
    have hq' := (mid_wires_iff _ cc B N hb hn q).1 hq
    exact applyNat_congr_within B (B + 2*N + 1) _
      (cuccaro_uma_chain_reverse_within N B B (B + 2*N + 1) le_rfl le_rfl) f f'
      (fun r h1 h2 => hagree r ((mid_wires_iff _ cc B N hb hn r).2 ⟨h1, by omega⟩))
      q hq'.1 (by omega)

/-! ## §4  the chained circuit IS the direct row's circuit -/

/-- `adder_correct`'s circuit is the sequence of the two gadget circuits, definitionally. -/
theorem adder_circuit_is_chain (dim N B : Nat) :
    gateCom dim (cuccaro_n_bit_adder_full N B)
      = Com.useq (gateCom dim (cuccaro_maj_chain N B))
          (gateCom dim (cuccaro_uma_chain_reverse N B)) := rfl

/-- ★ the chained row, restated on `adder_correct`'s own circuit: the two proofs meet. -/
theorem adder_correct_via_chain (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple shAdderReq shDefs (F + (2*N+1)) c dim
      (gateCom dim (cuccaro_n_bit_adder_full N B)) := by
  rw [adder_circuit_is_chain]
  exact adder_from_chain F c dim N B hnc hbc hdim

/-! ## §5  gates -/

#verify_clean FormalRV.QParamSpec.CorpusShor.mid_wires_iff
#verify_clean FormalRV.QParamSpec.CorpusShor.post_wires_sub
#verify_clean FormalRV.QParamSpec.CorpusShor.cell_wire_mem
#verify_clean FormalRV.QParamSpec.CorpusShor.adder_from_chain
#verify_clean FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain

end FormalRV.QParamSpec.CorpusShor
