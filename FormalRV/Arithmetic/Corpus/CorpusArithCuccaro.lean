/-
  FormalRV.QParamSpec.CorpusArithCuccaro — ★★★★★ **`FormalRV/Arithmetic/Adder/cuccaro.prog`,
  BOUND TO LEAN.**

  ★ THE POINT OF THIS FILE.  `PLAN_ARITHMETIC_PORT.md` says a row is DONE only when the Lean
  obligation **is** the parse of the block — a `qparmspec_def` constant read out of a `.prog` —
  and never a theorem proving the same mathematics beside it.  `Adder/cuccaro.prog` was written to
  be READ; this file is what makes it a claim rather than a comment.

  ★★ EVERY ROW HERE GOES THROUGH `BasisRail` §12c `specTriple_of_gate_transplant`, the transplant
  driver, and PROVES NO ARITHMETIC.  The mathematics is `FormalRV/Arithmetic/`'s and is quoted:

      ccAdder             `cuccaro_adder_correct_full`          (CuccaroAdderCorrectness.lean)
      ccPrepareConstRead  `cuccaro_prepareConstRead_at_read`    (CuccaroAddConst.lean:82)

  ⚠⚠ THIS IS NOT A SECOND RAIL, AND THE REUSE IS THE PROOF OF THAT.  `adder_basisOf`,
  `wires_carry`/`_odd`/`_even` and the two chain-shape lemmas in `CorpusShor` are all stated over
  an ARBITRARY `DefEnv` and an ARBITRARY env, so this file QUOTES them at `ccDefs`/`ccGadgets`
  rather than restating them.  That generality was `TRANSPLANT.md`'s habit #4 ("generalise a
  `define` lemma over the `DefEnv`") and it is what makes a second `.prog` over the same gates
  nearly free.  ⚠ If a lemma here ever needs a `shDefs`-specific copy, that is a signal the
  original was under-generalised — fix it there, do not fork it here.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean — the file is not a Lean
  dependency, and `touch` does not help (lake hashes content).  After editing `cuccaro.prog`,
  change THIS file or the constants below silently keep the OLD parse.  `scripts/check_arith_progs.py`
  runs the readers through `lake env lean`, which has no olean to replay.

  ⚠ REBUILD MARKER TOUCHED 2026-08-23 when `cuccaro.prog` had its `#` comments stripped.  The
  parse is unaffected (`Parser.lean:128 stripComment` splits on `#` and keeps the head, so a
  comment never reaches the reader) — but a `.prog` edit does NOT invalidate this olean, so the
  rows below would have kept the OLD parse silently.  Changing this file is what re-reads it.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Vanilla.Proof

namespace FormalRV.QParamSpec.CorpusArithCuccaro

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor
-- ⚠ `FormalRV.BQAlgo` is where the prior design's gates live (`cuccaro_MAJ`, `cuccaro_maj_chain`,
--   `cuccaro_n_bit_adder_full`, …).  `CorpusShor.lean:144` opens it for the same reason; without
--   it every gate name here becomes an autoImplicit variable of unknown type rather than an error.
open FormalRV.BQAlgo
open FormalRV.Framework.BaseCom Matrix

/-! ## §1 THE FILE, AS A PARSE -/

prog_env ccGadgets from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog"
qparmspec_defs ccDefs from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog"

qparmspec_def ccAdderReq from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccAdder"
qparmspec_def ccMajChainReq from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccMajChain"
qparmspec_def ccUmaChainRevReq from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccUmaChainRev"
qparmspec_def ccPrepReq from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccPrepareConstRead"

/-- ⚠ ANTI-DRIFT: the file's gadget count, pinned.  A gadget added or removed breaks the build
    here rather than silently changing what the rows below are about. -/
-- ★ IT FIRED, AND THAT IS THE POINT: 18 → 23 when `cuccaro.prog` gained the five SQIR mod-add
--   blocks.  A silent count would have let the rows below drift onto a different file.
theorem ccGadgets_count : ccGadgets.length = 23 := rfl

theorem ccAdderReq_present : (ccAdderReq.assumes.isSome && ccAdderReq.ensures.isSome) = true := rfl
theorem ccPrepReq_present : (ccPrepReq.assumes.isSome && ccPrepReq.ensures.isSome) = true := rfl

/-! ## §2 THE CIRCUIT — obligation 1 of `TRANSPLANT.md`, over `ccGadgets`

★ The two chain-SHAPE lemmas (`cuccaro_maj_chain_eq_headGate`,
`cuccaro_uma_chain_reverse_eq_downGate`) are pure `Gate` facts with no env in them at all, so they
are quoted from `CorpusShor` unchanged.  What is genuinely new is only that the CELLS lower in
THIS file's gadget env — and since `elabAt` literalises arguments immediately, that is `rfl`.

⚠ THE FUEL IS PART OF THE STATEMENT.  A `.seq` decrements it (`elab_seq` is `f+1 ↦ f`), so from an
outer `F+8` the two chain calls sit at `F+4` after the call and one `seq`.  Stating a cell pin at
the wrong fuel does not fail loudly — the `show` fails with a shape error that points at the loop
rather than at the cell. -/

theorem ccMajCell_lower (dim a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+4) env
        (Circ.call "ccMAJ" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_MAJ a (a+1) (a+2))) := by
  have h : (FormalRV.QParam.elabAt ccGadgets [] (F+4) env
      (Circ.call "ccMAJ" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+(a+1))))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+a)))
                 (Com.embedU (BaseUCom.CCX (0+a) (0+(a+1)) (0+(a+2)))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

theorem ccUmaCell_lower (dim a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+4) env
        (Circ.call "ccUMA" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_UMA a (a+1) (a+2))) := by
  have h : (FormalRV.QParam.elabAt ccGadgets [] (F+4) env
      (Circ.call "ccUMA" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CCX (0+a) (0+(a+1)) (0+(a+2))))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+a)))
                 (Com.embedU (BaseUCom.CNOT (0+a) (0+(a+1)))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

/-- the HEAD-FIRST loop, lowered — §12b `toBaseCom_unrollHead_gate` plus the shape lemma. -/
theorem ccMajChain_unroll_lower (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollHead
        (fun k => FormalRV.QParam.elabAt ccGadgets [] (F+4) (("k", 0+k) :: env)
          (Circ.call "ccMAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain N B)) := by
  rw [toBaseCom_unrollHead_gate [] venv 0 N _
        (fun k => cuccaro_MAJ (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => by simpa using ccMajCell_lower dim (B + 2*(0+k)) F _ venv),
      cuccaro_maj_chain_eq_headGate N B]

/-- the DESCENDING loop, lowered — §12b `toBaseCom_downFrom_gate`.  ⚠ A THIRD induction: it
    changes the SEED, not the tail, which is why the seed is an explicit argument. -/
theorem ccUmaChainRev_unroll_lower (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt ccGadgets [] (F+4) (("k", k) :: env)
          (Circ.call "ccUMA" (litTriple (B + 2*k)) MapExpr.idM)) N).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) := by
  show (FormalRV.QParam.downFrom _ Circ.skip N).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_downFrom_gate [] venv 0 _
        (fun k => cuccaro_UMA (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => ccUmaCell_lower dim (B + 2*k) F _ venv) N Circ.skip Gate.I rfl,
      cuccaro_uma_chain_reverse_eq_downGate N B]

theorem ccMajChain_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+8) env
        (Circ.call "ccMajChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain N B)) :=
  ccMajChain_unroll_lower dim N B (F+2) env venv

theorem ccUmaChainRev_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+8) env
        (Circ.call "ccUmaChainRev" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) :=
  ccUmaChainRev_unroll_lower dim N B (F+2) env venv

/-- ★★★★★★ **THE PARSE OF `ccAdder` IS `cuccaro_n_bit_adder_full`.**  Obligation 1, closed. -/
theorem ccAdder_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+8) env
        (Circ.call "ccAdder" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_n_bit_adder_full N B)) := by
  show (match (FormalRV.QParam.unrollHead
                 (fun k => FormalRV.QParam.elabAt ccGadgets [] (F+4) (("k", 0+k) :: env)
                   (Circ.call "ccMAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toBaseCom
                     [] dim venv 0,
               (FormalRV.QParam.unrollDown
                 (fun k => FormalRV.QParam.elabAt ccGadgets [] (F+4) (("k", k) :: env)
                   (Circ.call "ccUMA" (litTriple (B + 2*k)) MapExpr.idM)) N).toBaseCom
                     [] dim venv 0 with
         | some x, some y => some (Com.useq x y)
         | _, _ => none) = _
  rw [ccMajChain_unroll_lower dim N B F env venv, ccUmaChainRev_unroll_lower dim N B F env venv]
  rfl

theorem ccAdder_lower (dim N B : Nat) :
    (FormalRV.QParam.elabAt ccGadgets [] 8 [("n", N), ("base", B)]
        (Circ.call "ccAdder" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_n_bit_adder_full N B)) :=
  ccAdder_lower_G dim N B 0 _ _

/-! ## §3 THE OBLIGATION — pinned by `rfl`, so a `.prog` drift breaks the build

⚠ `TRANSPLANT.md` condition 2: `assumes`/`ensures`/`binders` come from the `qparmspec_def`
constant and are NEVER restated inline.  These three `rfl`s are what make that true — edit a band
in `cuccaro.prog` and this file goes red rather than proving something else. -/

theorem ccAdder_binders : ccAdderReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "n"))), ("v", some (SExpr.pow (.lit 2) (.var "n")))] :=
  rfl

theorem ccAdder_assumes : ccAdderReq.assumes
    = some { ket := .w (Writer.tensor
        (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
          (Writer.ketE (.var "v")
            (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
              (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
        (Writer.ketE (.var "u")
          (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
            (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
            (.lit 2)))) } := rfl

theorem ccAdder_ensures : ccAdderReq.ensures
    = some { ket := .w (Writer.tensor
        (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
          (Writer.ketE (SExpr.mod (SExpr.add (.var "u") (.var "v")) (SExpr.pow (.lit 2) (.var "n")))
            (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
              (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
        (Writer.ketE (.var "u")
          (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
            (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
            (.lit 2)))) } := rfl

/-! ## §4 ★★★★★★ THE ROW — through §12c, and it proves NO arithmetic

★ Compare `CorpusShor.adder_correct`, which is the SAME row hand-rolled through §4's
`specTriple_of_basis_relabel`: that version carries the CHANNEL as a second obligation and closes
it with `c_eval_gateCom _ hwt _`.  Here §12c takes `hwt` up front and the channel never appears.

★ What is left is `TRANSPLANT.md`'s two obligations and nothing else:
  (A) `adder_basisOf` — ALREADY PROVED, and DefEnv-general, so it is quoted at `ccDefs`;
  (B) the three `ensures` cell families, each read straight off `cuccaro_adder_correct_full`:
        the CARRY wire   — its fourth conjunct;
        the SUM band     — `cuccaro_target_val_testBit` composed with `_target_val = (u+v) % 2^n`;
        the READ band    — `cuccaro_read_val_testBit` composed with `_read_val = u`. -/

set_option maxHeartbeats 4000000 in
theorem ccAdder_correct (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple ccAdderReq ccDefs F c dim (gateCom dim (cuccaro_n_bit_adder_full N B)) := by
  have hwt : Gate.WellTyped dim (cuccaro_n_bit_adder_full N B) :=
    gate_wellTyped_mono
      (cuccaro_adder_correct_full N B 0 0 (Nat.two_pow_pos N) (Nat.two_pow_pos N)).1 (by omega)
  refine specTriple_of_gate_transplant ccAdderReq ccDefs F c dim
    (cuccaro_n_bit_adder_full N B) _ _
    (fun c' => cuccaro_input_F B false
        (toN (SExpr.evalF ccDefs F c' (.var "u"))) (toN (SExpr.evalF ccDefs F c' (.var "v"))))
    ccAdder_assumes ccAdder_ensures rfl rfl hwt ?_
  rw [ccAdder_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hb : SExpr.evalF ccDefs F cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : SExpr.evalF ccDefs F cc (SExpr.var "n") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hu : SExpr.evalF ccDefs F cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : SExpr.evalF ccDefs F cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  -- the two binder bounds ARE `< 2^N`
  have hpow : ∀ (d : Ctx), SExpr.evalF ccDefs F d (SExpr.var "n") = (N : ℂ) →
      toN (SExpr.evalF ccDefs F d (SExpr.pow (.lit 2) (.var "n"))) = 2^N := by
    intro d hd; exact valN_toN (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) hd)
  have hjuN : ju < 2^N := by
    rw [hpow c (valN_var _ _ _ _ _ hnc)] at hju; exact hju
  have hjvN : jv < 2^N := by
    rw [hpow (c.withVar "u" ((ju : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc))] at hjv
    exact hjv
  -- ★ `enc` NORMALISED ONCE, then rewritten INSIDE each branch: `underBinders … []` is only DEFEQ
  --   to its body, so a `rw` before the `refine ⟨_,_⟩` finds nothing (TRANSPLANT.md §12c).
  have henc : cuccaro_input_F B false
      (toN (SExpr.evalF ccDefs F cc (.var "u"))) (toN (SExpr.evalF ccDefs F cc (.var "v")))
      = cuccaro_input_F B false ju jv := by
    rw [valN_toN hu, valN_toN hv]
  have hfull := cuccaro_adder_correct_full N B ju jv hjuN hjvN
  refine ⟨?_, ?_⟩
  · -- (A) THE ENCODING BRIDGE — quoted, not proved.
    -- ⚠ `simp only`, NOT `rw`: `underBinders … []` hands the goal over with `enc` still an
    --   UNREDUCED beta-redex `(fun c' => …) cc`, and `rw` matches syntactically so it finds
    --   nothing.  `simp only` beta-reduces first.  This is the `rw`-inside-each-branch trap
    --   `BasisRail` §12c warns about, in its other half.
    simp only [henc]
    exact adder_basisOf ccDefs F cc B N ju jv hb hn hu hv hjuN hjvN
  · -- (B) THE OLD THEOREM, PER CELL.
    intro p hp
    simp only [henc]
    simp only [writerCells, wires_carry ccDefs F cc B hb, wires_odd ccDefs F cc B N hb hn,
               wires_even ccDefs F cc B N hb hn, List.mem_append] at hp
    have hV : toN (SExpr.evalF ccDefs F cc
        (SExpr.mod (SExpr.add (.var "u") (.var "v")) (SExpr.pow (.lit 2) (.var "n"))))
        = (ju + jv) % 2^N :=
      valN_toN (valN_mod _ _ _ _ _ (ju+jv) (2^N)
        (valN_add _ _ _ _ _ ju jv hu hv)
        (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) hn) (Nat.two_pow_pos N))
    set f' := Gate.applyNat (cuccaro_n_bit_adder_full N B) (cuccaro_input_F B false ju jv) with hf'
    rcases hp with (hp | hp) | hp
    · -- the CARRY wire — `cuccaro_adder_correct_full`'s fourth conjunct
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, hfull.2.2.2⟩
    · -- the SUM band
      simp only [hV, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe]
      have := cuccaro_target_val_testBit N B f' q.2 hlt
      rw [hfull.2.1] at this
      rw [show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega, ← this]
    · -- the READ band, restored
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, valN_toN hu]
      have := cuccaro_read_val_testBit N B f' q.2 hlt
      rw [hfull.2.2.1] at this
      rw [show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega, ← this]

/-- ★★★★★★ **THE TWO HALVES MEET.**  The circuit `hC` is the PARSE, and the row is about it. -/
theorem ccAdder_meets_its_spec (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt ccGadgets [] 8 [("n", N), ("base", B)]
            (Circ.call "ccAdder" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
              [] dim [("n", N), ("base", B)] 0 = some C) :
    specTriple ccAdderReq ccDefs F c dim C := by
  rw [ccAdder_lower] at hC
  cases hC
  exact ccAdder_correct F c dim N B hnc hbc hdim

/-- ⚠⚠ ANTI-VACUITY.  `B + 2*N + 1 ≤ dim` and `hC` are discharged TOGETHER at the smallest legal
    setting (`n = 1`, `base = 0`, `dim = 3`), with `hC` supplied by the corpus's OWN lowering
    rather than assumed.  Without this the row is satisfiable by a circuit that was never built. -/
theorem ccAdder_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ)) :
    specTriple ccAdderReq ccDefs F c 3 (gateCom 3 (cuccaro_n_bit_adder_full 1 0)) :=
  ccAdder_meets_its_spec F c 3 1 0 hnc hbc (by omega) _ (ccAdder_lower 3 1 0)

/-- The paper's two-bit Cuccaro instance, obtained through the canonical parsed-source path. -/
theorem ccAdder_two_bit_meets_its_spec (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ))
    (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ)) :
    specTriple ccAdderReq ccDefs F c 5 (gateCom 5 (cuccaro_n_bit_adder_full 2 0)) :=
  ccAdder_meets_its_spec F c 5 2 0 hnc hbc (by omega) _ (ccAdder_lower 5 2 0)

#print axioms ccAdder_two_bit_meets_its_spec


/-! ## §5 ★★★★★★ THE SECOND ROW — `ccPrepareConstRead`, and what it cost

★ The body is `50_Shor.prog`'s `prepConst` verbatim (a loop whose CELL is a compile-time branch on
a PARAMETER), so `pcCell` and `pcFold_eq_gateCom` are quoted from `CorpusShor` unchanged — both are
statements about `BaseCom`/`Gate` with no env in them.  Only the CELL LOWERING is restated, because
its statement names the gadget env; its proof is the same three lines.

★★ WHAT THIS ROW COST, and it is the point of the section: **one generalisation, no new proof.**
`sh_xorN_value` was pinned to `shDefs` and would otherwise have had to be COPIED here.  Instead
`xorN_value_gen` now takes the `DefEnv` and the two `define` lookups as HYPOTHESES — two extra
arguments, ZERO proof changes — and serves `50_Shor.prog`, `20_Grover.prog` and this file at once.
That is the treatment `bit_value_gen` already had, applied to the corpus's most-reused `define`.

⚠ THE LOOP-INVARIANT PROBLEM DOES NOT ARISE HERE, and that is §12c doing its job.  A hand-rolled
proof of this loop needs `xorLow` — the partial value after `k` steps — because the `ensures` value
`xorN bits u cst` is FALSE at every intermediate step.  Through the transplant driver the loop
collapses to ONE `Gate` and `cuccaro_prepareConstRead_at_read` is read per cell. -/

theorem cc_bit_lookup : ccDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem cc_xorN_lookup : ccDefs.find? (fun p => p.1 == "xorN")
    = some ("xorN", { params := ["k","x","y"], body := xorNBody }) := rfl

/-- the CELL, lowered in THIS file's gadget env.  ⚠ `(if p then a else b).toBaseCom` is NOT
    `rfl`-equal to `if p then a.toBaseCom else b.toBaseCom` at a symbolic `p` — do the `by_cases`
    FIRST, then `elab_ite`. -/
theorem ccPcCell_lower (dim B C k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+6) (("b", 0+k) :: env)
        (pcBodyL B C)).toBaseCom [] dim venv 0
      = some (pcCell dim 0 B C k) := by
  rw [Nat.zero_add]
  unfold pcCell
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = true := hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

/-- ★★★★★★ **THE PARSE OF `ccPrepareConstRead` IS `cuccaro_prepareConstRead`.** -/
theorem ccPrep_lower_G (dim bits B C F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+8) env
        (Circ.call "ccPrepareConstRead" [GExpr.lit bits, GExpr.lit B, GExpr.lit C]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_prepareConstRead bits B C)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt ccGadgets [] (F+6) (("b", 0+k) :: env)
            (pcBodyL B C)) bits).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_unrollAsc [] dim venv 0 _ _
        (fun k => ccPcCell_lower dim B C k F env venv) bits, pcFold_eq_gateCom]

theorem ccPrep_lower (dim bits B C : Nat) :
    (FormalRV.QParam.elabAt ccGadgets [] 8 [("bits", bits), ("base", B), ("cst", C)]
        (Circ.call "ccPrepareConstRead" [GExpr.var "bits", GExpr.var "base", GExpr.var "cst"]
          MapExpr.idM)).toBaseCom [] dim [("bits", bits), ("base", B), ("cst", C)] 0
      = some (gateCom dim (cuccaro_prepareConstRead bits B C)) :=
  ccPrep_lower_G dim bits B C 0 _ _

/-! ## the OBLIGATION, pinned -/

theorem ccPrep_binders : ccPrepReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits")))] := rfl

theorem ccPrep_assumes : ccPrepReq.assumes
    = some { ket := .w (Writer.ketE (.var "u")
        (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
          (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits"))) (.lit 1))
          (.lit 2))) } := rfl

theorem ccPrep_ensures : ccPrepReq.ensures
    = some { ket := .w (Writer.ketE (SExpr.app "xorN" [.var "bits", .var "u", .var "cst"])
        (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
          (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits"))) (.lit 1))
          (.lit 2))) } := rfl

set_option maxHeartbeats 4000000 in
theorem ccPrep_correct (F : Nat) (c : Ctx) (dim bits B C : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hdim : B + 2*bits + 1 ≤ dim) :
    specTriple ccPrepReq ccDefs (F + (bits+1)) c dim
      (gateCom dim (cuccaro_prepareConstRead bits B C)) := by
  refine specTriple_of_gate_transplant ccPrepReq ccDefs (F + (bits+1)) c dim
    (cuccaro_prepareConstRead bits B C) _ _
    (fun c' => writeBits (strideWires (B+2) 2 bits)
        (toN (SExpr.evalF ccDefs (F + (bits+1)) c' (.var "u"))) (fun _ => false))
    ccPrep_assumes ccPrep_ensures rfl rfl
    (cuccaro_prepareConstRead_wellTyped bits B C dim (by omega)) ?_
  rw [ccPrep_binders]
  intro ju hju
  set cc := c.withVar "u" ((ju : Nat) : ℂ) with hccx
  have hb : ∀ f, SExpr.evalF ccDefs f cc (SExpr.var "base") = (B : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : ∀ f, SExpr.evalF ccDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hCv : ∀ f, SExpr.evalF ccDefs f cc (SExpr.var "cst") = (C : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hcc)
  have hu : ∀ f, SExpr.evalF ccDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  -- ★ the `define` chain, through the GENERALISED lemma — no `ccDefs` copy was written.
  have hXN : toN (SExpr.evalF ccDefs (F + (bits+1)) cc
      (SExpr.app "xorN" [.var "bits", .var "u", .var "cst"])) = xorNN bits ju C :=
    valN_toN (xorN_value_gen ccDefs cc_xorN_lookup cc_bit_lookup ju C bits F cc _ _ _ hn hu hCv)
  refine ⟨?_, ?_⟩
  · -- (A) the ENCODING BRIDGE — `basisOf`'s `.ketE` arm IS a `writeBits` of this value.
    simp only [basisOf, wires_pc ccDefs (F + (bits+1)) cc B bits (hb _) (hn _)]
  · -- (B) the OLD THEOREM, per cell.
    intro p hp
    simp only [writerCells, wires_pc ccDefs (F + (bits+1)) cc B bits (hb _) (hn _), hXN,
               List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
    refine ⟨by simp only [hqe]; omega, ?_⟩
    simp only [hqe, valN_toN (hu _)]
    rw [show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega,
        cuccaro_prepareConstRead_at_read bits B C q.2 hlt,
        show B + 2 * q.2 + 2 = B + 2 + 2 * q.2 by omega,
        writeBits_stride_at (B+2) 2 ju (by omega) bits (fun _ => false) q.2 hlt,
        testBit_xorNN ju C bits q.2 hlt]

theorem ccPrep_meets_its_spec (F : Nat) (c : Ctx) (dim bits B C : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hdim : B + 2*bits + 1 ≤ dim) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt ccGadgets [] 8 [("bits", bits), ("base", B), ("cst", C)]
            (Circ.call "ccPrepareConstRead" [GExpr.var "bits", GExpr.var "base", GExpr.var "cst"]
              MapExpr.idM)).toBaseCom [] dim [("bits", bits), ("base", B), ("cst", C)] 0
              = some Cm) :
    specTriple ccPrepReq ccDefs (F + (bits+1)) c dim Cm := by
  rw [ccPrep_lower] at hC2
  cases hC2
  exact ccPrep_correct F c dim bits B C hnc hbc hcc hdim

/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering. -/
theorem ccPrep_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((3 : Nat) : ℂ)) :
    specTriple ccPrepReq ccDefs (F + (2+1)) c 5
      (gateCom 5 (cuccaro_prepareConstRead 2 0 3)) :=
  ccPrep_meets_its_spec F c 5 2 0 3 hnc hbc hcc (by omega) _ (ccPrep_lower 5 2 0 3)

/-! ## §M `ccPrepareMaskedConstRead` — the MASKED wall, and it is `ascGate` too

★★ THE FIRST STEP OF THE `ModMult` CHAIN.  `mmStep`/`mmConstGate`/`mmInPlace` all sit on
`ccCtrlModAddConst`, which sits on `ccCondAdd`, which opens and closes with this gadget.  Nothing
in `ModMult/modmult.prog` can be a row until this is lowered.

★ `sqir_prepareMaskedConstRead` (`Cuccaro/CuccaroSQIRCondAdd.lean:36`) is written
`| 0 => I | n+1 => seq (prev) (cond (testBit N n) (CX flagPos (q_start + 2*n + 2)) I)` — the
UNIFORM ascending recursion, so §12b′'s `ascGate` covers it and the bridge is an induction whose
step is `rfl`.  Exactly as `prepareConstRead` and `prepareMaskedConstRead` were on the Gidney side;
three gadgets across two layouts, one rail lemma.

⚠ The legacy argument order is `(bits, q_start, N, flagPos)` and the `.prog`'s is
`(bits, base, cst, ctl)` — the SAME order, but `N` here is the CONSTANT, not the modulus.  Reading
`N` as a modulus would be a different circuit. -/

def ccPmCellG (B C ctl k : Nat) : Gate :=
  if Nat.testBit C k then Gate.CX ctl (B + 2*k + 2) else Gate.I

theorem sqir_prepareMaskedConstRead_eq_ascGate (B C ctl : Nat) : ∀ n : Nat,
    sqir_prepareMaskedConstRead n B C ctl = ascGate (ccPmCellG B C ctl) n :=
  -- ★ §12b‴ supplies the induction; what is left is the one thing that is special here.
  -- ⚠ THE LEGACY USES `cond` (`bif`), THIS FILE USES `if … = true`.  Equal but NOT definitionally
  --   so: `by_cases` splits the PROPOSITION and leaves `bif (testBit C k)` unreduced, so both
  --   branches fail on `rfl`.  Splitting the BOOL ITSELF reduces both spellings at once.
  -- ⚠ `cases … <;> rfl` alone is NOT enough here, unlike the other families: the meta-rule's
  --   hypothesis leaves the LEGACY side still FOLDED at `k+1`, so the bool split rewrites only the
  --   corpus cell.  Naming the split (`hb`) and letting `simp` unfold the recursion reduces both
  --   spellings at once.
  ascGate_of_recursion rfl (fun k => by
    cases hb : Nat.testBit C k <;>
      simp [sqir_prepareMaskedConstRead, ccPmCellG, hb])

abbrev pmBodyL (B C ctl : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit C) (GExpr.var "b"))
    (Circ.CX (GExpr.lit ctl)
      (GExpr.add (GExpr.add (GExpr.lit B) (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
        (GExpr.lit 2)))
    Circ.skip

theorem ccPmCell_lower (dim B C ctl k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+6) (("b", 0+k) :: env)
        (pmBodyL B C ctl)).toBaseCom [] dim venv 0
      = some (gateCom dim (ccPmCellG B C ctl k)) := by
  rw [Nat.zero_add]
  unfold ccPmCellG
  -- ⚠ `(if p then a else b).toBaseCom` is NOT `rfl`-equal to `if p then a.toBaseCom else …` at a
  --   symbolic `p`; the `by_cases` must come FIRST, then `elab_ite`.  Same note as `ccPcCell_lower`.
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = true := hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    exact congrArg some (by simp only [Nat.zero_add]; rfl)
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

/-- ★★★★★★ **THE PARSE OF `ccPrepareMaskedConstRead` IS `sqir_prepareMaskedConstRead`.** -/
theorem ccPrepMasked_lower_G (dim bits B C ctl F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+8) env
        (Circ.call "ccPrepareMaskedConstRead"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit ctl] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gateCom dim (sqir_prepareMaskedConstRead bits B C ctl)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt ccGadgets [] (F+6) (("b", 0+k) :: env)
            (pmBodyL B C ctl)) bits).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_unrollAsc_gate [] venv 0 _ (ccPmCellG B C ctl)
        (fun k => ccPmCell_lower dim B C ctl k F env venv) bits,
      sqir_prepareMaskedConstRead_eq_ascGate B C ctl bits]

/-- ⚠⚠ ANTI-VACUITY: the masked wall is NOT the identity — at `C = 1` it emits a real `CX`, so
    `ascGate` is being handed a tree with content rather than a fold of `Gate.I`. -/
theorem ccPmCellG_is_not_trivial (B ctl : Nat) :
    ccPmCellG B 1 ctl 0 = Gate.CX ctl (B + 2) := by
  unfold ccPmCellG
  rw [if_pos (by decide)]

/-! ## §M2 `ccCondAdd` / `ccCondSub` — and the legacy spine matches EXACTLY

★ `sqir_conditionalAddConstGate` (`CuccaroSQIRCondAdd.lean:190`) is
`seq prep (seq adder prep)` — right-nested, the SAME shape a three-statement body parses to — so
the parse IS the legacy gate as a TERM, not merely as an action.  `ccCondAddG_eq` is an `rfl`.

★ FUEL: outer `12`, call 1 + outer seq 1 ⇒ s₁ at `10`; inner seq 1 ⇒ s₂, s₃ at `9`.
`ccPrepareMaskedConstRead` needs `F+8` (10 = 2+8, 9 = 1+8) and `ccAdder` needs `F+8` (9 = 1+8). -/

def ccCondAddG (bits B C ctl : Nat) : Gate :=
  Gate.seq (sqir_prepareMaskedConstRead bits B C ctl)
    (Gate.seq (cuccaro_n_bit_adder_full bits B) (sqir_prepareMaskedConstRead bits B C ctl))

/-- ★★ **THE PARSE IS THE LEGACY GATE, AS A TERM.**  Unlike the Gidney side — where `gidAdderG`
re-associates and the two only agree on `applyNat` — here nothing had to be re-associated. -/
theorem ccCondAddG_eq (bits B C ctl : Nat) :
    ccCondAddG bits B C ctl = sqir_conditionalAddConstGate bits B C ctl := rfl

theorem ccCondAdd_lower (dim bits B C ctl F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+12) env
        (Circ.call "ccCondAdd" [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit ctl]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (sqir_conditionalAddConstGate bits B C ctl)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := ccGadgets) (aenv := []) (f := F+11) (env := env)
        (n := "ccCondAdd") rfl
        [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit ctl] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (ccPrepMasked_lower_G dim bits B C ctl (F+2) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (ccAdder_lower_G dim bits B (F+1) env venv)
      (ccPrepMasked_lower_G dim bits B C ctl (F+1) env venv))

/-- ★ `ccCondSub` is a ONE-line wrapper and the legacy is too:
`sqir_conditionalSubConstGate bits q N flag = sqir_conditionalAddConstGate bits q (2^bits - N) flag`
(`:200`).  So the row is `ccCondAdd_lower` at a shifted argument. -/
theorem ccCondSub_lower (dim bits B N ctl F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+13) env
        (Circ.call "ccCondSub" [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit ctl]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (sqir_conditionalSubConstGate bits B N ctl)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := ccGadgets) (aenv := []) (f := F+12) (env := env)
        (n := "ccCondSub") rfl
        [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit ctl] rfl]
  exact ccCondAdd_lower dim bits B (2^bits - N) ctl F env venv

/-! ## §M3 `ccCompareConstForward` — the comparator's forward half, pinned to the legacy term

★ `cuccaro_compareConstForwardGate` (`Cuccaro/CuccaroCompare.lean:102`) is
`seq (prepareConstRead bits q (2^bits - N)) (maj_chain bits q)` — the two-statement body, term for
term.  ⚠ It deliberately does NOT uncompute: the read register is left dirty, because uncomputing
would erase the flag.  That is why the corpus has a separate `ccMajChainInv` statement downstream
rather than a symmetric wrapper. -/

theorem ccCompareConstForward_lower (dim bits B N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+10) env
        (Circ.call "ccCompareConstForward" [GExpr.lit bits, GExpr.lit B, GExpr.lit N]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_compareConstForwardGate bits B N)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := ccGadgets) (aenv := []) (f := F+9) (env := env)
        (n := "ccCompareConstForward") rfl
        [GExpr.lit bits, GExpr.lit B, GExpr.lit N] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (ccPrep_lower_G dim bits B (2^bits - N) F env venv)
    (ccMajChain_lower_G dim bits B F env venv)

/-- ★ `ccSubConstReverseOnly` — the mirror half: `ccUmaChainRev` then the same const wall.
⚠ There is NO single legacy `def` for this one, so the pin is to the COMPOSITE gate written here.
That is honest — the corpus block exists to be composed into `ccSubConst`, and the prior design
never gave the half a name. -/
def ccSubConstReverseOnlyG (bits B N : Nat) : Gate :=
  Gate.seq (cuccaro_uma_chain_reverse bits B) (cuccaro_prepareConstRead bits B (2^bits - N))

theorem ccSubConstReverseOnly_lower (dim bits B N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+10) env
        (Circ.call "ccSubConstReverseOnly" [GExpr.lit bits, GExpr.lit B, GExpr.lit N]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ccSubConstReverseOnlyG bits B N)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := ccGadgets) (aenv := []) (f := F+9) (env := env)
        (n := "ccSubConstReverseOnly") rfl
        [GExpr.lit bits, GExpr.lit B, GExpr.lit N] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (ccUmaChainRev_lower_G dim bits B F env venv)
    (ccPrep_lower_G dim bits B (2^bits - N) F env venv)

/-! ## §M4 `ccMajChainInv` — the DESCENDING loop, joined to the legacy by §12b‴

⚠⚠ **THE LEGACY RECURSES ON THE SUFFIX, THE FOLD ON THE SEED.**
`cuccaro_maj_chain_inv (n+1) q = seq (cuccaro_maj_chain_inv n (q+2)) (MAJ_inv q …)` shifts the
BASE INDEX; `downGate gt seed (n+1) = downGate gt (seq seed (gt n)) n` grows the SEED.  They build
the same tree and a direct induction cannot see it — the hypotheses are about different things.
`BasisRail` §12b‴ `downGate_peel` is the join, and it is why this bridge is six lines. -/

def ccMajInvCellG (B k : Nat) : Gate :=
  cuccaro_MAJ_inv (B + 2*k) (B + 2*k + 1) (B + 2*k + 2)

theorem cuccaro_maj_chain_inv_eq_downGate : ∀ (n B : Nat),
    cuccaro_maj_chain_inv n B = downGate (ccMajInvCellG B) Gate.I n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
      intro B
      show Gate.seq (cuccaro_maj_chain_inv m (B + 2)) _ = _
      rw [ih (B + 2), downGate_peel (ccMajInvCellG B) m Gate.I]
      -- the shifted cell map IS the cell map at the shifted base: `B + 2*(k+1) = (B+2) + 2*k`
      have hshift : (fun k => ccMajInvCellG B (k+1)) = ccMajInvCellG (B + 2) := by
        funext k
        show cuccaro_MAJ_inv (B + 2*(k+1)) _ _ = cuccaro_MAJ_inv ((B+2) + 2*k) _ _
        congr 1 <;> omega
      rw [hshift]
      -- and cell 0 of the map at base `B` is the legacy's own head, `B + 2*0 = B`
      simp [ccMajInvCellG]

/-- the `ccMAJinv` CELL, lowered.  ⚠ Note the two `CX`s share the CONTROL `cw = a+2` and differ in
    TARGET (`a`, then `a+1`) — `cuccaro_MAJ_inv a b c = seq (CCX a b c) (seq (CX c a) (CX c b))`
    (`CuccaroSQIRStyle.lean:54`).  Getting that pair the wrong way round would still typecheck. -/
theorem ccMajInvCell_lower (dim a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+4) env
        (Circ.call "ccMAJinv" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_MAJ_inv a (a+1) (a+2))) := by
  have h : (FormalRV.QParam.elabAt ccGadgets [] (F+4) env
      (Circ.call "ccMAJinv" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CCX (0+a) (0+(a+1)) (0+(a+2))))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+a)))
                 (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+(a+1)))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

/-- the DESCENDING loop, lowered — §12b `toBaseCom_downFrom_gate` plus §12b‴'s shape bridge. -/
theorem ccMajChainInv_unroll_lower (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt ccGadgets [] (F+4) (("k", k) :: env)
          (Circ.call "ccMAJinv" (litTriple (B + 2*k)) MapExpr.idM)) N).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain_inv N B)) := by
  show (FormalRV.QParam.downFrom _ Circ.skip N).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_downFrom_gate [] venv 0 _ (ccMajInvCellG B)
        (fun k => ccMajInvCell_lower dim (B + 2*k) F _ venv) N Circ.skip Gate.I rfl,
      cuccaro_maj_chain_inv_eq_downGate N B]

/-- ★★★★★★ **THE PARSE OF `ccMajChainInv` IS `cuccaro_maj_chain_inv`.** -/
theorem ccMajChainInv_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+8) env
        (Circ.call "ccMajChainInv" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain_inv N B)) :=
  ccMajChainInv_unroll_lower dim N B (F+2) env venv

/-! ## §M5 `ccCompareConst` — four statements, and NO legacy composite to pin to

⚠ THERE IS NO `cuccaro_compareConstGate` IN THE PRIOR DESIGN — only the FORWARD half
(`cuccaro_compareConstForwardGate`, `:102`) and its top-carry theorem.  The full comparator
(forward, copy the carry out, then uncompute) exists only as this corpus block.  So the pin is to
the composite defined here, and that is stated rather than dressed up as reuse.

★ THE UNCOMPUTE IS WHY THE BLOCK IS FOUR STATEMENTS.  The forward half deliberately leaves the read
register dirty (uncomputing would erase the flag), so the carry must be copied to `flag` FIRST and
only then may `ccMajChainInv` + the const wall restore the workspace.  The order is load-bearing.

★ FUEL: outer 12 ⇒ s₁ at 10, s₂ at 9, s₃ and s₄ at 8 — which is exactly what
`ccCompareConstForward_lower` (10) and the two `F+8` lemmas want. -/

def ccCompareConstG (bits B N flag : Nat) : Gate :=
  Gate.seq (cuccaro_compareConstForwardGate bits B N)
    (Gate.seq (Gate.CX (B + 2*bits) flag)
      (Gate.seq (cuccaro_maj_chain_inv bits B)
        (cuccaro_prepareConstRead bits B (2^bits - N))))

theorem ccCompareConst_lower (dim bits B N flag F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+12) env
        (Circ.call "ccCompareConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit flag]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ccCompareConstG bits B N flag)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := ccGadgets) (aenv := []) (f := F+11) (env := env)
        (n := "ccCompareConst") rfl
        [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit flag] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (ccCompareConstForward_lower dim bits B N F env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (congrArg some (by simp only [Nat.zero_add]; rfl))
      (toBaseCom_seq [] venv 0 _ _ _ _
        (ccMajChainInv_lower_G dim bits B F env venv)
        (ccPrep_lower_G dim bits B (2^bits - N) F env venv)))

/-! ## §M6 `ccCtrlCompareConst` — five statements, the MASKED comparator

★ Same skeleton as `ccCompareConst` with the const wall replaced by the MASKED one, so the whole
comparison is conditioned on `ctl`.  Again no legacy composite exists; the pin is to the gate below.

★ FUEL: outer 13 ⇒ s₁ at 11, s₂ at 10, s₃ at 9, s₄ and s₅ at 8 — and every callee wants `F+8`
(11 = 3+8, 10 = 2+8, 8 = 0+8). -/

def ccCtrlCompareConstG (bits B C ctl flag : Nat) : Gate :=
  Gate.seq (sqir_prepareMaskedConstRead bits B (2^bits - C) ctl)
    (Gate.seq (cuccaro_maj_chain bits B)
      (Gate.seq (Gate.CX (B + 2*bits) flag)
        (Gate.seq (cuccaro_maj_chain_inv bits B)
          (sqir_prepareMaskedConstRead bits B (2^bits - C) ctl))))

theorem ccCtrlCompareConst_lower (dim bits B C ctl flag F : Nat)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+13) env
        (Circ.call "ccCtrlCompareConst"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit ctl, GExpr.lit flag]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ccCtrlCompareConstG bits B C ctl flag)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := ccGadgets) (aenv := []) (f := F+12) (env := env)
        (n := "ccCtrlCompareConst") rfl
        [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit ctl, GExpr.lit flag] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (ccPrepMasked_lower_G dim bits B (2^bits - C) ctl (F+3) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (ccMajChain_lower_G dim bits B (F+2) env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _
        (congrArg some (by simp only [Nat.zero_add]; rfl))
        (toBaseCom_seq [] venv 0 _ _ _ _
          (ccMajChainInv_lower_G dim bits B F env venv)
          (ccPrepMasked_lower_G dim bits B (2^bits - C) ctl F env venv))))

/-! ## §M7 ★★★★★★ `ccCtrlModAddConst` — THE FIRST **CONDITIONAL BODY** IN THE PORT

⚠⚠ **THE GUARD IS PART OF THE CIRCUIT.**  The block is `if not cst = 0:` over five statements, so
at `cst = 0` the gadget is `Circ.skip` — `Gate.I` — and at `cst ≠ 0` it is the five-statement
pipeline.  A row that ignored the guard would be about a different circuit at exactly one point,
and `cst = 0` is a REACHABLE argument (`mmStep` passes `(a * 2^j) % N`, which IS `0` whenever
`N ∣ a * 2^j`).  That is why `mmConstGate`'s `requires` carries `∀ w < bits . 0 < (a * 2^w) % N`.

★ THE FUEL IS WHY THE COMPOSITES WERE GENERALISED.  Five statements put the callees at five
DIFFERENT depths, and `ccCondAdd`(12) / `ccCompareConst`(12) / `ccCondSub`(13) /
`ccCtrlCompareConst`(13) cannot all sit at one numeral.  Stating each at `F + k` lets every
position pick its own `F` — the same reason `ccAdder_lower_G` was written that way. -/

def ccCtrlModAddConstG (bits B N C ctl flag : Nat) : Gate :=
  if C = 0 then Gate.I
  else
    Gate.seq (ccCondAddG bits B C ctl)
      (Gate.seq (ccCompareConstG bits B N flag)
        (Gate.seq (sqir_conditionalSubConstGate bits B N flag)
          (Gate.seq (ccCtrlCompareConstG bits B C ctl flag) (Gate.CX ctl flag))))

/-- ★★★★★★ **THE PARSE OF `ccCtrlModAddConst`, GUARD AND ALL.**

⚠⚠ **THE SOURCE READS `if not cst = 0:` AND THE PARSE IS `GPred.isZero` WITH THE BRANCHES
SWAPPED** — `Circ.ite (GPred.isZero (var "cst")) Circ.skip <body>`.  `GPred` has only THREE
constructors (`testBit`, `isZero`, `nonzero`, `GateLang.lean:169`): there is no `not` and no `eq`
in the predicate language, so the parser normalises the negation into the branch ORDER.  I guessed
`GPred.nonzero` from the source text and was WRONG; reading the parse is what settled it.  ★ The
gate below is unaffected — `if C = 0 then Gate.I else …` is what both spellings mean — but a proof
written against the guessed predicate does not even elaborate.

⚠ **THE FUEL MUST BE `F + 19`, NOT THE NUMERAL 19.**  `elab_ite` is stated at `?f + 1`, and a
numeral literal does not MATCH that pattern syntactically (`19` is `OfNat.ofNat 19`, not `18 + 1`),
so `rw [elab_ite]` reports "did not find an occurrence" on an otherwise correct goal.  With `F+19`
the body sits at `F+18 = (F+17)+1` and the rewrite fires.

★ FUEL: call 1 + guard 1 ⇒ the branch body starts at `F+17`, putting the five statements at
`F+16, F+15, F+14, F+13, F+13` — exactly what `ccCondAdd`(F+12), `ccCompareConst`(F+12),
`ccCondSub`(F+13) and `ccCtrlCompareConst`(F+13) want once each picks its own offset. -/
theorem ccCtrlModAddConst_lower (dim bits B N C ctl flag F : Nat)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt ccGadgets [] (F+19) env
        (Circ.call "ccCtrlModAddConst"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit ctl, GExpr.lit flag]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ccCtrlModAddConstG bits B N C ctl flag)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := ccGadgets) (aenv := []) (f := F+18) (env := env)
        (n := "ccCtrlModAddConst") rfl
        [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit ctl,
         GExpr.lit flag] rfl]
  -- ⚠⚠ `elab_ite` CANNOT FIRE ON THE RAW GOAL: after `elab_call_idM` the body is still wrapped in
  --   `Circ.substE`, so its head is not syntactically a `Circ.ite` and `rw` reports "did not find
  --   an occurrence".  This `show` performs the substitution — and writing it out IS the statement
  --   that the parse is what the source reads as, which is the whole point of the port.
  show (FormalRV.QParam.elabAt ccGadgets [] (F+18) env
      (Circ.ite (GPred.isZero (GExpr.lit C)) Circ.skip
        (Circ.seq
          (Circ.call "ccCondAdd"
            [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit ctl] MapExpr.idM)
          (Circ.seq
            (Circ.call "ccCompareConst"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit flag] MapExpr.idM)
            (Circ.seq
              (Circ.call "ccCondSub"
                [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit flag] MapExpr.idM)
              (Circ.seq
                (Circ.call "ccCtrlCompareConst"
                  [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit ctl, GExpr.lit flag]
                  MapExpr.idM)
                (Circ.CX (GExpr.lit ctl) (GExpr.lit flag)))))))).toBaseCom [] dim venv 0 = _
  unfold ccCtrlModAddConstG
  by_cases hc : C = 0
  · -- GUARD TRUE ⇒ the THEN branch, which is `Circ.skip`; `gateCom dim Gate.I` IS `Com.cskip`.
    have hp : (GPred.isZero (GExpr.lit C)).eval env [] = true := by
      simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hc]
    rw [if_pos hc, FormalRV.QParam.elab_ite, hp]
    rfl
  · -- GUARD FALSE ⇒ the ELSE branch: four composites and a `CX`.
    have hp : (GPred.isZero (GExpr.lit C)).eval env [] = false := by
      simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hc]
    rw [if_neg hc, FormalRV.QParam.elab_ite, hp]
    exact toBaseCom_seq [] venv 0 _ _ _ _
      (ccCondAdd_lower dim bits B C ctl (F+4) env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _
        (ccCompareConst_lower dim bits B N flag (F+3) env venv)
        (toBaseCom_seq [] venv 0 _ _ _ _
          (ccCondSub_lower dim bits B N flag (F+1) env venv)
          (toBaseCom_seq [] venv 0 _ _ _ _
            (ccCtrlCompareConst_lower dim bits B C ctl flag F env venv)
            (congrArg some (by simp only [Nat.zero_add]; rfl)))))

end FormalRV.QParamSpec.CorpusArithCuccaro
