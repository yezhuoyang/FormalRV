/-
  FormalRV.Audit.CainXu2026.Semantic.RelocAdder — `relocAdder`, CAIN–XU's row.

  ⚠⚠ **THE MACHINERY IS NOT HERE ANY MORE — IT IS SHARED, AND ON PURPOSE.**
  `relocAdder`, `relocMajChain`, `relocUmaChainRev`, `cuccaroMAJ` and `cuccaroUMA` are
  BYTE-IDENTICAL in `80_CainXu2026.prog` and `60_GE2021.prog`.  §12–§12e (the interleaved→separated
  transport, the two `Gate` families, the action bridge, the encoding facts) moved to
  `FormalRV.QParamSpec.Corpus.RelocAdderBasis`, so `60_GE2021.prog`'s `gRunwayAdd` reuses them
  instead of forcing a second copy of 530 lines.  A paper lane must never import another paper
  lane; a shared RAIL module is how two papers reuse one proof.

  ★ WHAT REMAINS HERE IS EXACTLY WHAT IS CAIN–XU's: the three lowerings AT `cxGadgets` (§12c″ —
  each is the shared theorem plus the `rfl`s that only hold for THIS gadget table), and §12f, the
  row itself with its `requires` pins and its anti-vacuity witness.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.Fanout
-- ★ §12–§12e, shared with `60_GE2021.prog`.  It in turn quotes `RelocatedTransport` (the
--   SEPARATED-band adder) and `BabbushLookupAddValue` (the register decode) — both
--   `#verify_clean` where they live, so neither is re-proved anywhere.
import FormalRV.QParamSpec.Corpus.RelocAdderBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusRelocAdder
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxRelocAdderReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "relocAdder"

/-! ### §12c″ THE LOWERINGS, AT `cxGadgets`

⚠ A lowering is the ONE thing that cannot be shared: `elabAt cxGadgets … (Circ.call "cuccaroMAJ" …)`
reduces only because `cxGadgets.find` computes, and that is a fact about THIS `.prog`'s gadget
table.  Each `rfl` below is therefore a check that `80_CainXu2026.prog` really does define these
five gadgets with these bodies — if a gadget were renamed or its body edited, THIS is what would go
red, which is exactly where the failure belongs. -/

theorem relocMajChain_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+7) env
        (Circ.call "relocMajChain" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocMajGt n accBase addBase) n)) :=
  relocMajChain_lower_gen cxGadgets dim n accBase addBase F env venv rfl rfl (fun _ => rfl)

/-- ★ the UMA half.  ⚠ Its predicate is `n - 1 - k = 0`, not `k = 0` — the `.prog` fires the
BOUNDARY cell on the LAST trip, because the reversed chain's index is `n-1-k`. -/
theorem relocUmaChainRev_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+7) env
        (Circ.call "relocUmaChainRev" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (relocUmaGt n accBase addBase) n)) :=
  relocUmaChainRev_lower_gen cxGadgets dim n accBase addBase F env venv rfl
    (fun _ => rfl) (fun _ => rfl)

/-- ★★★★★★ **THE WHOLE `relocAdder`, LOWERED** — obligation 1 of `TRANSPLANT.md`, both halves. -/
theorem relocAdder_lower (dim n accBase addBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+9) env
        (Circ.call "relocAdder" [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (FormalRV.Framework.Gate.seq
                (ascGate (relocMajGt n accBase addBase) n)
                (ascGate (relocUmaGt n accBase addBase) n))) :=
  relocAdder_lower_gen cxGadgets dim n accBase addBase F env venv rfl
    (relocMajChain_lower dim n accBase addBase F env venv)
    (relocUmaChainRev_lower dim n accBase addBase F env venv)

/-! ### §12f ★★★★★★ **THE ROW** — §12c's transplant, and it proves NO arithmetic

★ Every arithmetic fact is QUOTED:
  the SUM band  — `relocated_sumCorrect`, read per-bit through `decodeReg_testBit`;
  the ADD band  — `relocated_addendRestored`, then `encReloc_add`;
  the CARRY     — `relocated_ancRestored`.
⚠ Unlike `50_Shor.prog`'s adder row, there is NO legacy encoding to hit: those three theorems take
an ARBITRARY `f` with `f (addBase+n) = false`, so the corpus's own `assumes` assignment IS their
`f`.  That is the whole reason this row needed no new mathematics. -/

theorem relocAdder_binders : cxRelocAdderReq.binders
    = [("x", some (SExpr.pow (.lit 2) (.var "n"))),
       ("y", some (SExpr.pow (.lit 2) (.var "n")))] := rfl

set_option maxHeartbeats 4000000 in
theorem relocAdder_correct (F dim n accBase addBase : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ))
    (hacc : c.lookupVar "accBase" = ((accBase : ℕ) : ℂ))
    (hadd : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hv : accBase + n ≤ addBase) (hdim : addBase + n + 1 ≤ dim) :
    specTriple cxRelocAdderReq cxDefs F c dim
      (gateCom dim (FormalRV.Framework.Gate.seq (ascGate (relocMajGt n accBase addBase) n)
        (ascGate (relocUmaGt n accBase addBase) n))) := by
  refine specTriple_of_gate_transplant cxRelocAdderReq cxDefs F c dim _ _ _
    (fun c' => encReloc n accBase addBase
        (toN (SExpr.evalF cxDefs F c' (.var "x"))) (toN (SExpr.evalF cxDefs F c' (.var "y"))))
    rfl rfl rfl rfl (relocAdder_wellTyped dim n accBase addBase hv hdim) ?_
  rw [relocAdder_binders]
  intro jx hjx jy hjy
  set cc := (c.withVar "x" ((jx : Nat) : ℂ)).withVar "y" ((jy : Nat) : ℂ) with hcc
  have hn' : SExpr.evalF cxDefs F cc (SExpr.var "n") = (n : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hn)
  have hacc' : SExpr.evalF cxDefs F cc (SExpr.var "accBase") = (accBase : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hacc)
  have hadd' : SExpr.evalF cxDefs F cc (SExpr.var "addBase") = (addBase : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hadd)
  have hx : SExpr.evalF cxDefs F cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hy : SExpr.evalF cxDefs F cc (SExpr.var "y") = ((jy : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have haccn : SExpr.evalF cxDefs F cc (SExpr.add (.var "accBase") (.var "n"))
      = ((accBase + n : Nat) : ℂ) := valN_add _ _ _ _ _ _ _ hacc' hn'
  have haddn : SExpr.evalF cxDefs F cc (SExpr.add (.var "addBase") (.var "n"))
      = ((addBase + n : Nat) : ℂ) := valN_add _ _ _ _ _ _ _ hadd' hn'
  -- ⚠ the two binder bounds ARE `< 2^n`, and they are what turn `decodeReg`'s `% 2^n` into
  --   the values themselves (`encReloc_decodes`).
  have hpow : ∀ (d : Ctx), SExpr.evalF cxDefs F d (SExpr.var "n") = (n : ℂ) →
      toN (SExpr.evalF cxDefs F d (SExpr.pow (.lit 2) (.var "n"))) = 2^n := by
    intro d hd; exact valN_toN (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) hd)
  have hjxN : jx < 2^n := by rw [hpow c (valN_var _ _ _ _ _ hn)] at hjx; exact hjx
  have hjyN : jy < 2^n := by
    rw [hpow (c.withVar "x" ((jx : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hn))] at hjy
    exact hjy
  -- ★ `enc` normalised ONCE, then rewritten INSIDE each branch (Rail §12c's trap).
  have henc : encReloc n accBase addBase
      (toN (SExpr.evalF cxDefs F cc (.var "x"))) (toN (SExpr.evalF cxDefs F cc (.var "y")))
      = encReloc n accBase addBase jx jy := by rw [valN_toN hx, valN_toN hy]
  have hclean : encReloc n accBase addBase jx jy (addBase + n) = false :=
    encReloc_carry n accBase addBase jx jy hv
  have hdec := encReloc_decodes n accBase addBase jx jy hv hjxN hjyN
  have hsum : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) n
        (FormalRV.BQAlgo.Gate.applyNat (FormalRV.BQAlgo.relocatedAdderCircuit accBase addBase n)
          (encReloc n accBase addBase jx jy)) = (jx + jy) % 2^n := by
    rw [FormalRV.BQAlgo.relocated_sumCorrect n accBase addBase _ hv hclean, hdec.1, hdec.2]
  refine ⟨?_, ?_⟩
  · -- (A) THE ENCODING BRIDGE
    -- ⚠ `henc` is NOT needed here: `basisOf` unfolds to the two `writeBits`, and `valN_toN`
    --   normalises the two values in place — the beta-redex never survives to need rewriting.
    simp only [basisOf,
      wires_range_q cxDefs F cc _ _ accBase (accBase+n) hacc' haccn,
      wires_range_q cxDefs F cc _ _ addBase (addBase+n) hadd' haddn,
      wires_one_q cxDefs F cc _ (addBase+n) haddn,
      Nat.add_sub_cancel_left, valN_toN hx, valN_toN hy,
      List.foldl_cons, List.foldl_nil]
    exact encReloc_setAt n accBase addBase jx jy hv
  · -- (B) THE OLD THEOREMS, PER CELL.
    intro p hp
    simp only [henc]
    rw [relocAdder_applyNat accBase addBase n hv]
    have hV : toN (SExpr.evalF cxDefs F cc
        (SExpr.mod (SExpr.add (.var "x") (.var "y")) (SExpr.pow (.lit 2) (.var "n"))))
        = (jx + jy) % 2^n :=
      valN_toN (valN_mod _ _ _ _ _ (jx+jy) (2^n)
        (valN_add _ _ _ _ _ jx jy hx hy)
        (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) hn') (Nat.two_pow_pos n))
    simp only [writerCells,
      wires_range_q cxDefs F cc _ _ accBase (accBase+n) hacc' haccn,
      wires_range_q cxDefs F cc _ _ addBase (addBase+n) hadd' haddn,
      wires_one_q cxDefs F cc _ (addBase+n) haddn,
      Nat.add_sub_cancel_left, hV, valN_toN hy, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · -- the SUM band — `relocated_sumCorrect`, read per-bit
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem accBase 1 n q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show accBase + 1 * q.2 = accBase + q.2 from by omega]
      rw [← hsum, FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit
            (fun i => accBase + i) n _ q.2 hlt]
    · -- the ADD band, restored
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem addBase 1 n q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show addBase + 1 * q.2 = addBase + q.2 from by omega]
      rw [FormalRV.BQAlgo.relocated_addendRestored n accBase addBase _ hv q.2 hlt]
      exact encReloc_add n accBase addBase jx jy q.2 hlt
    · -- the CARRY ancilla, returned clean
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, FormalRV.BQAlgo.relocated_ancRestored n accBase addBase _ hv hclean⟩

/-- ★★★★★★ **THE TWO HALVES MEET.**  The `Gate` is the PARSE (§12c's `_lower`), and the row is
about it — so the theorem above is a statement about `80_CainXu2026.prog`, not about a
hand-built circuit. -/
theorem relocAdder_spec_is_about_the_parsed_call (F dim n accBase addBase : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ))
    (hacc : c.lookupVar "accBase" = ((accBase : ℕ) : ℂ))
    (hadd : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hv : accBase + n ≤ addBase) (hdim : addBase + n + 1 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+9) env
          (Circ.call "relocAdder"
            [GExpr.lit n, GExpr.lit accBase, GExpr.lit addBase] MapExpr.idM)).toBaseCom
          [] dim venv 0 = some C
      ∧ specTriple cxRelocAdderReq cxDefs F c dim C :=
  ⟨_, relocAdder_lower dim n accBase addBase G env venv,
     relocAdder_correct F dim n accBase addBase c hn hacc hadd hv hdim⟩

/-- ⚠⚠ ANTI-VACUITY at `n = 2, accBase = 0, addBase = 4, dim = 7` — the smallest width at which the
MAJ chain has two cells (so §12b⁗'s re-association is doing real work) and the requires holds. -/
theorem relocAdder_is_satisfiable :
    ∃ C : BaseCom 7,
      (elabAt cxGadgets [] 9 [] (Circ.call "relocAdder"
          [GExpr.lit 2, GExpr.lit 0, GExpr.lit 4] MapExpr.idM)).toBaseCom [] 7 [] 0 = some C
      ∧ specTriple cxRelocAdderReq cxDefs 0
          (ctxOf cxRelocAdderReq 7 [("n",2),("accBase",0),("addBase",4)]) 7 C :=
  relocAdder_spec_is_about_the_parsed_call 0 7 2 0 4 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega) (by omega) 0 [] []

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
