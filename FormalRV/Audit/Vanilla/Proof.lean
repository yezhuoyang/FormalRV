/-
  FormalRV.QParamSpec.CorpusShor — ★★★★★ **`50_Shor.prog`, BOUND TO LEAN.**

  ★ The corpus's largest file: 25 gadgets, 26 spec blocks, and — measured by the corpus survey on
  2026-08-22 — **24 of 26 are `basis → basis`**, i.e. in scope for
  `BasisRail.specTriple_of_basis_relabel`.

  ⚠ This file could not be bound until 2026-08-22: `parseChecked` refused it with "`define ` calls
  `BasicSetting(…)`, which is declared LATER" — of a `define` sitting FIFTY-THREE LINES ABOVE its
  use.  The reader skips `define` bodies by design, so its `DefCtx.defs` was always empty and every
  call from a `requires` landed in the forward-reference branch.  Fixed in `Parser.lean`; the
  program half parses now, which is what makes `prog_env` below possible.

  ⚠⚠ Shor's `resource` line is REFUTED and must NOT be ported —
  `shor-corpus-resource-line-is-refuted-do-not-port`.  This file binds the STATE columns.

  ⚠⚠⚠ **2026-08-23 — `50_Shor.prog` CARRIED A SILENTLY WRONG CIRCUIT IN SIX GADGETS, NOW REPAIRED.**
  `adder`, `condAdd`, `condSub`, `compareConst`, `ctrlCompare` and `cAddModN` passed the bare names
  `q` and `c` where their parameters are `base` and `cst` — `adder`'s body read `majChain(n, q)`.
  Neither name is bound, and `GExpr.eval` reads an unbound variable as **0** (`GateLang.lean:79`,
  `.getD 0`), so the whole arithmetic stack elaborated AT BASE 0 whatever `base` it was called with,
  and `cst` collapsed to `0` (making `prepMasked` a no-op).  Measured before the repair: at
  `n = 1, base = 5`, `adder` emitted `CX(2,1); CX(2,0); CCX(0,1,2); …` — wires 0–2, not 5–7, while
  its `assumes` places everything at `base`.  The two halves could not have met at any `base ≠ 0`.

  ★ It was a TYPO, not a design: the same bodies write `CX(base+2*bits, flag)` correctly one line
  away, and `cAddModN`'s guard `if not c = 0` matches the resource line's `nz(cst)`.  `q` and `c`
  are the SPACE TAGS of `q[…]`/`c[…]`, which is how the slip happened.  19 call sites repaired by
  exact-string replacement with asserted counts.  Resource lines are untouched — no shipped NUMBER
  changes; only the wires the program actually names.

  ⚠ `scripts/check_gadget_body_scope.py` is the control that would have caught it, and now does;
  `checkFile` scopes `define` bodies and `spec requires` but NOT gadget bodies.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
-- ★★ THE RELEASE CALCULUS.  `measurePhase` (§17) is a measure-and-fix-up band, which is exactly
--    what `FormalRV.Examples.Grover.Readout.ez_recordBandAt` is about.  ⚠ Do NOT re-derive it here — the same import
--    is what `Corpus/MeasAdder/Proof.lean` and `Corpus/Primer/Proof.lean` already do.
import FormalRV.Examples.Grover.Readout
-- ★★ THE PREVIOUS DESIGN'S VERIFIED ARITHMETIC.  `50_Shor.prog`'s `MAJ`/`majChain`/
--    `umaChainRev`/`adder` ARE the Cuccaro tree; reuse it, never re-derive it.
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderCorrectness
-- for `cuccaro_target_val_testBit` / `cuccaro_read_val_testBit`: the BITWISE form
-- the corpus's `ensures` cells are written in.
import FormalRV.Arithmetic.Adder.Cuccaro
-- for `cuccaro_maj_chain_inv` and `_after_chain_eq_id` — ⚠ the INVERSE chain lives here,
-- not in `CuccaroFull.lean` alongside the forward one.
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRStyle
import FormalRV.Arithmetic.Cuccaro.CuccaroCompare
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Arithmetic.ModMult.ModMultCorrectness
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.QParamSpec.ExprLemmas
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

/-- ★ the `@ id()` map IS the identity map.  ⚠ ONE COPY: `ProgramRow.lean` and
    `WorkBandLinearity.lean` each carried a byte-identical `rfl` of this, and they are siblings —
    neither imports the other — so it belongs in their common ancestor, which is this file. -/
theorem idm_isId : (MapExpr.gen (GExpr.var "#i")).isId = true := rfl

/-! ## §1 THE PROGRAM AND SPEC HALVES, FROM THE FILE

⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean — the file is not a Lean
dependency. After editing `50_Shor.prog`, change THIS file (not just `touch` it: lake hashes
content) or the constants below silently keep the OLD parse. -/

prog_env shGadgets from "FormalRV/Audit/Vanilla/50_Shor.prog"
qparmspec_defs shDefs from "FormalRV/Audit/Vanilla/50_Shor.prog"

/-! ## §2 THE TWENTY-SIX BLOCKS -/

qparmspec_def shShorReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "shor"
qparmspec_def shNparHReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "nparH"
qparmspec_def shModMulMCPReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "modMulMCP"
qparmspec_def shModMulInPlaceReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "modMulInPlace"
qparmspec_def shModMulConstReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "modMulConst"
qparmspec_def shCAddModNReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "cAddModN"
qparmspec_def shCondAddReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "condAdd"
qparmspec_def shAdderReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "adder"
qparmspec_def shMajChainReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "majChain"
qparmspec_def shMAJReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "MAJ"
qparmspec_def shUmaChainRevReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "umaChainRev"
qparmspec_def shUMAReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "UMA"
qparmspec_def shCompareConstReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "compareConst"
qparmspec_def shCondSubReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "condSub"
qparmspec_def shCtrlCompareReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "ctrlCompare"
qparmspec_def shQftInvReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "qftInv"
qparmspec_def shSwapWReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "swapW"
qparmspec_def shMeasurePhaseReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "measurePhase"
qparmspec_def shQubitSwapReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "qubitSwap"
qparmspec_def shRevRegSwapReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "revRegSwap"
qparmspec_def shEncodeAdapterReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "encodeAdapter"
qparmspec_def shPrepMaskedReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "prepMasked"
qparmspec_def shPrepConstReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "prepConst"
qparmspec_def shSwapAccMultReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "swapAccMult"
qparmspec_def shMajChainInvReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "majChainInv"
qparmspec_def shMAJinvReq from "FormalRV/Audit/Vanilla/50_Shor.prog" for "MAJinv"

/-! ## §3 ★★★ THE PINS -/

theorem shGadgets_count : shGadgets.length = 25 := rfl

theorem shShorReq_present : (shShorReq.assumes.isSome && shShorReq.ensures.isSome) = true := rfl
theorem shNparHReq_present : (shNparHReq.assumes.isSome && shNparHReq.ensures.isSome) = true := rfl
theorem shModMulMCPReq_present : (shModMulMCPReq.assumes.isSome && shModMulMCPReq.ensures.isSome) = true := rfl
theorem shModMulInPlaceReq_present : (shModMulInPlaceReq.assumes.isSome && shModMulInPlaceReq.ensures.isSome) = true := rfl
theorem shModMulConstReq_present : (shModMulConstReq.assumes.isSome && shModMulConstReq.ensures.isSome) = true := rfl
theorem shCAddModNReq_present : (shCAddModNReq.assumes.isSome && shCAddModNReq.ensures.isSome) = true := rfl
theorem shCondAddReq_present : (shCondAddReq.assumes.isSome && shCondAddReq.ensures.isSome) = true := rfl
theorem shAdderReq_present : (shAdderReq.assumes.isSome && shAdderReq.ensures.isSome) = true := rfl
theorem shMajChainReq_present : (shMajChainReq.assumes.isSome && shMajChainReq.ensures.isSome) = true := rfl
theorem shMAJReq_present : (shMAJReq.assumes.isSome && shMAJReq.ensures.isSome) = true := rfl
theorem shUmaChainRevReq_present : (shUmaChainRevReq.assumes.isSome && shUmaChainRevReq.ensures.isSome) = true := rfl
theorem shUMAReq_present : (shUMAReq.assumes.isSome && shUMAReq.ensures.isSome) = true := rfl
theorem shCompareConstReq_present : (shCompareConstReq.assumes.isSome && shCompareConstReq.ensures.isSome) = true := rfl
theorem shCondSubReq_present : (shCondSubReq.assumes.isSome && shCondSubReq.ensures.isSome) = true := rfl
theorem shCtrlCompareReq_present : (shCtrlCompareReq.assumes.isSome && shCtrlCompareReq.ensures.isSome) = true := rfl
theorem shQftInvReq_present : (shQftInvReq.assumes.isSome && shQftInvReq.ensures.isSome) = true := rfl
theorem shSwapWReq_present : (shSwapWReq.assumes.isSome && shSwapWReq.ensures.isSome) = true := rfl
theorem shMeasurePhaseReq_present : (shMeasurePhaseReq.assumes.isSome && shMeasurePhaseReq.ensures.isSome) = true := rfl
theorem shQubitSwapReq_present : (shQubitSwapReq.assumes.isSome && shQubitSwapReq.ensures.isSome) = true := rfl
theorem shRevRegSwapReq_present : (shRevRegSwapReq.assumes.isSome && shRevRegSwapReq.ensures.isSome) = true := rfl
theorem shEncodeAdapterReq_present : (shEncodeAdapterReq.assumes.isSome && shEncodeAdapterReq.ensures.isSome) = true := rfl
theorem shPrepMaskedReq_present : (shPrepMaskedReq.assumes.isSome && shPrepMaskedReq.ensures.isSome) = true := rfl
theorem shPrepConstReq_present : (shPrepConstReq.assumes.isSome && shPrepConstReq.ensures.isSome) = true := rfl
theorem shSwapAccMultReq_present : (shSwapAccMultReq.assumes.isSome && shSwapAccMultReq.ensures.isSome) = true := rfl
theorem shMajChainInvReq_present : (shMajChainInvReq.assumes.isSome && shMajChainInvReq.ensures.isSome) = true := rfl
theorem shMAJinvReq_present : (shMAJinvReq.assumes.isSome && shMAJinvReq.ensures.isSome) = true := rfl

/-! ## §4 ★★★★★ THE FIRST SHOR ROWS, DISCHARGED

★ Three cells, all `basis → basis`, all through `BasisRail.specTriple_of_basis_relabel`.
`swapW` and `qubitSwap` are the same three-CNOT cell under two names; `MAJ` is the primer's cell
with `cw` for `cin` and its `define` table taken from THIS file (`shDefs`).

⚠⚠ These rows are the reason `50_Shor.prog`'s seventeen bad wire references were found: the
lowering pins below do not hold against the old bodies.  `MAJ` lowered to `CCX (off+A) (off+B) 0`
— carry wire pinned to qubit 0 — and `shMaj_lower` is what refused it.

⚠ AND A BUILD TRAP: a `.prog` edit does NOT invalidate this module's olean, and `lake` hashes
CONTENT so a bare `touch` does not either.  The pins passed against a STALE parse until this file
itself was changed. -/

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo

theorem swapW_binders : shSwapWReq.binders
    = [("u", some (.lit 2)), ("v", some (.lit 2))] := rfl
theorem swapW_assumes : shSwapWReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                                (.ketE (.var "v") (.one .q (.var "b")))) } := rfl
theorem swapW_ensures : shSwapWReq.ensures
    = some { ket := .w (.tensor (.ketE (.var "v") (.one .q (.var "a")))
                                (.ketE (.var "u") (.one .q (.var "b")))) } := rfl
theorem swapW_lower (dim A B off : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("a",A),("b",B)]
        (Circ.call "swapW" [GExpr.var "a", GExpr.var "b"] MapExpr.idM)).toBaseCom
          [] dim [("a",A),("b",B)] off
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (off+A) (off+B)))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+B) (off+A)))
                          (Com.embedU (BaseUCom.CNOT (off+A) (off+B))))) := rfl

set_option maxHeartbeats 1000000 in
theorem swapW_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim A B : Nat)
    (hA : ∀ z1 z2 : ℂ, toN (SExpr.evalF de fuel
            ((c.withVar "u" z1).withVar "v" z2) (SExpr.var "a")) = A)
    (hB : ∀ z1 z2 : ℂ, toN (SExpr.evalF de fuel
            ((c.withVar "u" z1).withVar "v" z2) (SExpr.var "b")) = B)
    (hAd : A < dim) (hBd : B < dim) (hne : A ≠ B) :
    specTriple shSwapWReq de fuel c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT A B))
        (Com.useq (Com.embedU (BaseUCom.CNOT B A))
                  (Com.embedU (BaseUCom.CNOT A B)))) := by
  refine specTriple_of_basis_relabel shSwapWReq de fuel c dim _ _ _
    (fun c' => setAt (setAt (fun _ => false) A
                  (Nat.testBit (toN (SExpr.evalF de fuel c' (SExpr.var "v"))) 0))
                B (Nat.testBit (toN (SExpr.evalF de fuel c' (SExpr.var "u"))) 0))
    swapW_assumes swapW_ensures rfl rfl ?_
  rw [swapW_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" (ju : ℂ)).withVar "v" (jv : ℂ) with hcc
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  have hu : toN (SExpr.evalF de fuel cc (SExpr.var "u")) = ju := by
    simp only [SExpr.evalF, hcc]; simp [Ctx.withVar, Ctx.lookupVar, rt]
  have hv : toN (SExpr.evalF de fuel cc (SExpr.var "v")) = jv := by
    simp only [SExpr.evalF, hcc]; simp [Ctx.withVar, Ctx.lookupVar, rt]
  have hwa : Band.wires de fuel cc (Band.one Space.q (SExpr.var "a")) = [A] := by
    simp [Band.wires, hcc, hA]
  have hwb : Band.wires de fuel cc (Band.one Space.q (SExpr.var "b")) = [B] := by
    simp [Band.wires, hcc, hB]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwa, hwb, hu, hv, List.zipIdx, List.map, List.cons_append,
               List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hAd, by simp [setAt, hne, hu, hv]⟩
    · exact ⟨hBd, by simp [setAt, hu, hv]⟩
  · have hin : basisOf de fuel cc (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                    (.ketE (.var "v") (.one .q (.var "b")))) (fun _ => false)
        = setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0) := by
      simp [basisOf, writeBits, hwa, hwb, hu, hv, List.zipIdx]
    rw [hin]
    simp only [hu, hv]
    show c_eval (Com.embedU (BaseUCom.CNOT A B))
           (c_eval (Com.embedU (BaseUCom.CNOT B A))
             (c_eval (Com.embedU (BaseUCom.CNOT A B))
               (f_to_vec dim _ * (f_to_vec dim _)ᴴ))) = _
    set g := setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0) with hgd
    rw [c_eval_cx_basis dim A B hAd hBd hne g]
    set f1 := update g B (xor (g B) (g A)) with hf1
    rw [c_eval_cx_basis dim B A hBd hAd (Ne.symm hne) f1]
    set f2 := update f1 A (xor (f1 A) (f1 B)) with hf2
    rw [c_eval_cx_basis dim A B hAd hBd hne f2]
    have hfin : update f2 B (xor (f2 B) (f2 A))
        = setAt (setAt (fun _ => false) A (Nat.testBit jv 0)) B (Nat.testBit ju 0) := by
      -- the swap's middle wire cancels: `x ⊕ (y ⊕ x) = y`, total on Bool
      have bx : ∀ x y : Bool, (x ^^ (y ^^ x)) = y := by decide
      have by' : ∀ x y : Bool, ((y ^^ x) ^^ y) = x := by decide
      funext k
      simp only [hf2, hf1, hgd, update, setAt]
      by_cases h0 : k = A <;> by_cases h1 : k = B <;>
        simp [h0, h1, hne, Ne.symm hne, bx, by']
    rw [hfin]
    rfl

theorem qubitSwapW_binders : shQubitSwapReq.binders
    = [("u", some (.lit 2)), ("v", some (.lit 2))] := rfl
theorem qubitSwapW_assumes : shQubitSwapReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                                (.ketE (.var "v") (.one .q (.var "b")))) } := rfl
theorem qubitSwapW_ensures : shQubitSwapReq.ensures
    = some { ket := .w (.tensor (.ketE (.var "v") (.one .q (.var "a")))
                                (.ketE (.var "u") (.one .q (.var "b")))) } := rfl
theorem qubitSwapW_lower (dim A B off : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("a",A),("b",B)]
        (Circ.call "qubitSwap" [GExpr.var "a", GExpr.var "b"] MapExpr.idM)).toBaseCom
          [] dim [("a",A),("b",B)] off
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (off+A) (off+B)))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+B) (off+A)))
                          (Com.embedU (BaseUCom.CNOT (off+A) (off+B))))) := rfl

set_option maxHeartbeats 1000000 in
theorem qubitSwapW_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim A B : Nat)
    (hA : ∀ z1 z2 : ℂ, toN (SExpr.evalF de fuel
            ((c.withVar "u" z1).withVar "v" z2) (SExpr.var "a")) = A)
    (hB : ∀ z1 z2 : ℂ, toN (SExpr.evalF de fuel
            ((c.withVar "u" z1).withVar "v" z2) (SExpr.var "b")) = B)
    (hAd : A < dim) (hBd : B < dim) (hne : A ≠ B) :
    specTriple shQubitSwapReq de fuel c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT A B))
        (Com.useq (Com.embedU (BaseUCom.CNOT B A))
                  (Com.embedU (BaseUCom.CNOT A B)))) := by
  refine specTriple_of_basis_relabel shQubitSwapReq de fuel c dim _ _ _
    (fun c' => setAt (setAt (fun _ => false) A
                  (Nat.testBit (toN (SExpr.evalF de fuel c' (SExpr.var "v"))) 0))
                B (Nat.testBit (toN (SExpr.evalF de fuel c' (SExpr.var "u"))) 0))
    qubitSwapW_assumes qubitSwapW_ensures rfl rfl ?_
  rw [qubitSwapW_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" (ju : ℂ)).withVar "v" (jv : ℂ) with hcc
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  have hu : toN (SExpr.evalF de fuel cc (SExpr.var "u")) = ju := by
    simp only [SExpr.evalF, hcc]; simp [Ctx.withVar, Ctx.lookupVar, rt]
  have hv : toN (SExpr.evalF de fuel cc (SExpr.var "v")) = jv := by
    simp only [SExpr.evalF, hcc]; simp [Ctx.withVar, Ctx.lookupVar, rt]
  have hwa : Band.wires de fuel cc (Band.one Space.q (SExpr.var "a")) = [A] := by
    simp [Band.wires, hcc, hA]
  have hwb : Band.wires de fuel cc (Band.one Space.q (SExpr.var "b")) = [B] := by
    simp [Band.wires, hcc, hB]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwa, hwb, hu, hv, List.zipIdx, List.map, List.cons_append,
               List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hAd, by simp [setAt, hne, hu, hv]⟩
    · exact ⟨hBd, by simp [setAt, hu, hv]⟩
  · have hin : basisOf de fuel cc (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                    (.ketE (.var "v") (.one .q (.var "b")))) (fun _ => false)
        = setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0) := by
      simp [basisOf, writeBits, hwa, hwb, hu, hv, List.zipIdx]
    rw [hin]
    simp only [hu, hv]
    show c_eval (Com.embedU (BaseUCom.CNOT A B))
           (c_eval (Com.embedU (BaseUCom.CNOT B A))
             (c_eval (Com.embedU (BaseUCom.CNOT A B))
               (f_to_vec dim _ * (f_to_vec dim _)ᴴ))) = _
    set g := setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0) with hgd
    rw [c_eval_cx_basis dim A B hAd hBd hne g]
    set f1 := update g B (xor (g B) (g A)) with hf1
    rw [c_eval_cx_basis dim B A hBd hAd (Ne.symm hne) f1]
    set f2 := update f1 A (xor (f1 A) (f1 B)) with hf2
    rw [c_eval_cx_basis dim A B hAd hBd hne f2]
    have hfin : update f2 B (xor (f2 B) (f2 A))
        = setAt (setAt (fun _ => false) A (Nat.testBit jv 0)) B (Nat.testBit ju 0) := by
      -- the swap's middle wire cancels: `x ⊕ (y ⊕ x) = y`, total on Bool
      have bx : ∀ x y : Bool, (x ^^ (y ^^ x)) = y := by decide
      have by' : ∀ x y : Bool, ((y ^^ x) ^^ y) = x := by decide
      funext k
      simp only [hf2, hf1, hgd, update, setAt]
      by_cases h0 : k = A <;> by_cases h1 : k = B <;>
        simp [h0, h1, hne, Ne.symm hne, bx, by']
    rw [hfin]
    rfl

/-! ### MAJ — same cell as the primer's, but its `define` table is `shDefs` -/

theorem shMaj_binders : shMAJReq.binders
    = [("u", some (.lit 2)), ("v", some (.lit 2)), ("w", some (.lit 2))] := rfl
theorem shMaj_assumes : shMAJReq.assumes
    = some { ket := .w (.tensor (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                                         (.ketE (.var "v") (.one .q (.var "b"))))
                                (.ketE (.var "w") (.one .q (.var "cw")))) } := rfl
theorem shMaj_ensures : shMAJReq.ensures
    = some { ket := .w (.tensor (.tensor (.ketE (.xor (.var "u") (.var "w")) (.one .q (.var "a")))
                                         (.ketE (.xor (.var "v") (.var "w")) (.one .q (.var "b"))))
                                (.ketE (.app "maj3" [.var "u", .var "v", .var "w"])
                                       (.one .q (.var "cw")))) } := rfl
theorem shMaj_lower (dim A B CW off : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("a",A),("b",B),("cw",CW)]
        (Circ.call "MAJ" [GExpr.var "a", GExpr.var "b", GExpr.var "cw"] MapExpr.idM)).toBaseCom
          [] dim [("a",A),("b",B),("cw",CW)] off
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (off+CW) (off+B)))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+CW) (off+A)))
                          (Com.embedU (BaseUCom.CCX (off+A) (off+B) (off+CW))))) := rfl

theorem shMaj3_lookup : shDefs.find? (fun p => p.1 == "maj3")
    = some ("maj3", { params := ["u","v","w"],
                      body := (SExpr.var "w").xor
                                (SExpr.mul ((SExpr.var "u").xor (SExpr.var "w"))
                                           ((SExpr.var "v").xor (SExpr.var "w"))) }) := rfl

set_option maxHeartbeats 1000000 in
theorem shMaj3_unfold (fuel : Nat) (c : Ctx) (a b d : SExpr) :
    SExpr.evalF shDefs (fuel+1) c (SExpr.app "maj3" [a, b, d])
      = SExpr.evalF shDefs fuel
          { c with vars := [("u", SExpr.evalF shDefs fuel c a),
                            ("v", SExpr.evalF shDefs fuel c b),
                            ("w", SExpr.evalF shDefs fuel c d)] ++ c.vars }
          ((SExpr.var "w").xor
            (SExpr.mul ((SExpr.var "u").xor (SExpr.var "w"))
                       ((SExpr.var "v").xor (SExpr.var "w")))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [shMaj3_lookup]
  rfl

theorem shMajctx_u (c : Ctx) (x y z : ℂ) :
    ({ c with vars := [("u",x),("v",y),("w",z)] ++ c.vars } : Ctx).lookupVar "u" = x := rfl
theorem shMajctx_v (c : Ctx) (x y z : ℂ) :
    ({ c with vars := [("u",x),("v",y),("w",z)] ++ c.vars } : Ctx).lookupVar "v" = y := rfl
theorem shMajctx_w (c : Ctx) (x y z : ℂ) :
    ({ c with vars := [("u",x),("v",y),("w",z)] ++ c.vars } : Ctx).lookupVar "w" = z := rfl

set_option maxHeartbeats 1000000 in
theorem shMaj3_value (F : Nat) (c : Ctx) (ju jv jw : Nat)
    (hu : c.lookupVar "u" = (ju:ℂ)) (hv : c.lookupVar "v" = (jv:ℂ)) (hw : c.lookupVar "w" = (jw:ℂ)) :
    toN (SExpr.evalF shDefs (F+1) c (SExpr.app "maj3" [.var "u", .var "v", .var "w"]))
      = Nat.xor jw ((Nat.xor ju jw) * (Nat.xor jv jw)) := by
  rw [shMaj3_unfold]
  simp only [SExpr.evalF, shMajctx_u, shMajctx_v, shMajctx_w, hu, hv, hw]
  norm_num [toN, toI]
  congr 1
  rw [← Nat.cast_mul, Int.floor_natCast, Int.toNat_natCast]


set_option maxHeartbeats 2000000 in
theorem shMaj_correct (F : Nat) (c : Ctx) (dim A B CIN : Nat)
    (hA : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF shDefs (F+1)
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "a")) = A)
    (hB : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF shDefs (F+1)
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "b")) = B)
    (hC : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF shDefs (F+1)
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "cw")) = CIN)
    (hAd : A < dim) (hBd : B < dim) (hCd : CIN < dim)
    (hAB : A ≠ B) (hAC : A ≠ CIN) (hBC : B ≠ CIN) :
    specTriple shMAJReq shDefs (F+1) c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT CIN B))
        (Com.useq (Com.embedU (BaseUCom.CNOT CIN A))
                  (Com.embedU (BaseUCom.CCX A B CIN)))) := by
  unfold specTriple
  rw [shMaj_binders]
  intro ju hju jv hjv jw hjw
  show (match shMAJReq.assumes, shMAJReq.ensures with
        | some pre, some post => _
        | _, _ => False)
  rw [shMaj_assumes, shMaj_ensures]
  simp only [Assertion.asWriter, underBinders, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ (by rfl)]
  set cc := ((c.withVar "u" (ju:ℂ)).withVar "v" (jv:ℂ)).withVar "w" (jw:ℂ) with hcc
  -- the three binder bounds, as plain numerals
  have h2 : ∀ (cx : Ctx), toN (SExpr.evalF shDefs (F+1) cx (SExpr.lit 2)) = 2 := by
    intro cx; simp [SExpr.evalF, toN, toI]
  rw [h2] at hju hjv hjw
  -- the three binder values, read back out of the context
  have hlu : cc.lookupVar "u" = (ju:ℂ) := by rw [hcc]; rfl
  have hlv : cc.lookupVar "v" = (jv:ℂ) := by rw [hcc]; rfl
  have hlw : cc.lookupVar "w" = (jw:ℂ) := by rw [hcc]; rfl
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  have hu : toN (SExpr.evalF shDefs (F+1) cc (SExpr.var "u")) = ju := by
    simp only [SExpr.evalF, hlu]; exact rt ju
  have hv : toN (SExpr.evalF shDefs (F+1) cc (SExpr.var "v")) = jv := by
    simp only [SExpr.evalF, hlv]; exact rt jv
  have hw : toN (SExpr.evalF shDefs (F+1) cc (SExpr.var "w")) = jw := by
    simp only [SExpr.evalF, hlw]; exact rt jw
  -- the three bands
  have hwa : Band.wires shDefs (F+1) cc (Band.one Space.q (SExpr.var "a")) = [A] := by
    simp [Band.wires, hcc, hA]
  have hwb : Band.wires shDefs (F+1) cc (Band.one Space.q (SExpr.var "b")) = [B] := by
    simp [Band.wires, hcc, hB]
  have hwc : Band.wires shDefs (F+1) cc (Band.one Space.q (SExpr.var "cw")) = [CIN] := by
    simp [Band.wires, hcc, hC]
  have hgdef : basisOf shDefs (F+1) cc
      ((Writer.tensor (Writer.ketE (SExpr.var "u") (Band.one Space.q (SExpr.var "a")))
                      (Writer.ketE (SExpr.var "v") (Band.one Space.q (SExpr.var "b")))).tensor
        (Writer.ketE (SExpr.var "w") (Band.one Space.q (SExpr.var "cw")))) (fun _ => false)
      = setAt (setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0))
              CIN (Nat.testBit jw 0) := by
    simp [basisOf, writeBits, hwa, hwb, hwc, hu, hv, hw, List.zipIdx]
  rw [hgdef]
  set g := setAt (setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0))
             CIN (Nat.testBit jw 0) with hg
  have hgA : g A = Nat.testBit ju 0 := by simp [hg, setAt, hAB, hAC]
  have hgB : g B = Nat.testBit jv 0 := by simp [hg, setAt, hBC]
  have hgC : g CIN = Nat.testBit jw 0 := by simp [hg, setAt]
  show satisfiesWriter shDefs (F+1) cc dim _
      (c_eval (Com.embedU (BaseUCom.CCX A B CIN))
        (c_eval (Com.embedU (BaseUCom.CNOT CIN A))
          (c_eval (Com.embedU (BaseUCom.CNOT CIN B)) _)))
  rw [c_eval_cx_basis dim CIN B hCd hBd (Ne.symm hBC) g]
  set f1 := update g B (xor (g B) (g CIN)) with hf1
  rw [c_eval_cx_basis dim CIN A hCd hAd (Ne.symm hAC) f1]
  set f2 := update f1 A (xor (f1 A) (f1 CIN)) with hf2
  rw [c_eval_ccx_basis dim A B CIN hAd hBd hCd hAB hAC hBC f2]
  set f3 := update f2 CIN (xor (f2 CIN) (f2 A && f2 B)) with hf3
  have hf3A : f3 A = xor (Nat.testBit ju 0) (Nat.testBit jw 0) := by
    simp only [hf3, hf2, hf1, update]
    simp [hAB, hAC, hBC, Ne.symm hAB, Ne.symm hAC, Ne.symm hBC, hgA, hgB, hgC]
  have hf3B : f3 B = xor (Nat.testBit jv 0) (Nat.testBit jw 0) := by
    simp only [hf3, hf2, hf1, update]
    simp [hAB, hAC, hBC, Ne.symm hAB, Ne.symm hAC, Ne.symm hBC, hgA, hgB, hgC]
  have hf3C : f3 CIN = xor (Nat.testBit jw 0)
      ((xor (Nat.testBit ju 0) (Nat.testBit jw 0)) && (xor (Nat.testBit jv 0) (Nat.testBit jw 0))) := by
    simp only [hf3, hf2, hf1, update]
    simp [hAB, hAC, hBC, Ne.symm hAB, Ne.symm hAC, Ne.symm hBC, hgA, hgB, hgC]
  refine satisfiesWriter_of_support _ _ _ _ _ _ (outer_conjTranspose _) ?_
  show Writer.proj shDefs (F+1) cc dim _ * _ = _
  rw [writer_tensor_is_mul, writer_tensor_is_mul,
      writer_ketE_is_padBand, writer_ketE_is_padBand, writer_ketE_is_padBand, hwa, hwb, hwc]
  simp only [padBand, List.zipIdx, List.foldl, one_mul]
  -- the three ensures bits ARE the three evolved wires
  have ea : Nat.testBit (toN (SExpr.evalF shDefs (F+1) cc
      ((SExpr.var "u").xor (SExpr.var "w")))) 0 = f3 A := by
    rw [hf3A]
    simp only [SExpr.evalF, hlu, hlw]
    rw [rt, rt, rt]
    exact Nat.testBit_xor _ _ _
  have eb : Nat.testBit (toN (SExpr.evalF shDefs (F+1) cc
      ((SExpr.var "v").xor (SExpr.var "w")))) 0 = f3 B := by
    rw [hf3B]
    simp only [SExpr.evalF, hlv, hlw]
    rw [rt, rt, rt]
    exact Nat.testBit_xor _ _ _
  have ec : Nat.testBit (toN (SExpr.evalF shDefs (F+1) cc
      (SExpr.app "maj3" [.var "u", .var "v", .var "w"]))) 0 = f3 CIN := by
    rw [hf3C, shMaj3_value F cc ju jv jw hlu hlv hlw]
    have cu : ju = 0 ∨ ju = 1 := by omega
    have cv : jv = 0 ∨ jv = 1 := by omega
    have cw : jw = 0 ∨ jw = 1 := by omega
    rcases cu with rfl|rfl <;> rcases cv with rfl|rfl <;> rcases cw with rfl|rfl <;> decide
  rw [ea, eb, ec]
  have p0 : BaseUCom.proj A dim (f3 A) * f_to_vec dim f3 = f_to_vec dim f3 :=
    f_to_vec_proj_eq dim A hAd _ f3 rfl
  have p1 : BaseUCom.proj B dim (f3 B) * f_to_vec dim f3 = f_to_vec dim f3 :=
    f_to_vec_proj_eq dim B hBd _ f3 rfl
  have p2 : BaseUCom.proj CIN dim (f3 CIN) * f_to_vec dim f3 = f_to_vec dim f3 :=
    f_to_vec_proj_eq dim CIN hCd _ f3 rfl
  calc (BaseUCom.proj A dim (f3 A) * BaseUCom.proj B dim (f3 B) * BaseUCom.proj CIN dim (f3 CIN))
        * (f_to_vec dim f3 * (f_to_vec dim f3)ᴴ)
      = BaseUCom.proj A dim (f3 A) * (BaseUCom.proj B dim (f3 B)
          * (BaseUCom.proj CIN dim (f3 CIN) * f_to_vec dim f3)) * (f_to_vec dim f3)ᴴ := by
        simp [Matrix.mul_assoc]
    _ = f_to_vec dim f3 * (f_to_vec dim f3)ᴴ := by rw [p2, p1, p0]

/-! ## §5 `UMA` and `MAJinv` — the adder's other two cells

★ Same three-gate shape as `MAJ`, and neither needs a `define`: their `ensures` is written in `⊕`
and `*` directly.  `val_xor` / `val_mul_var` / `val_var` below reduce ANY such expression to a `Nat`
one, and are reusable across the whole corpus — every `⊕`/`*` `ensures` goes through them.

⚠ `u * v` is AND only because the binders bound `u`,`v` below 2.  The proof does not assume it: the
eight-way `rcases` on `u,v,w ∈ {0,1}` is what discharges it, so a binder that ever widened would
break this and not silently mean something else. -/

-- the three ensures expressions, as the file writes them
abbrev eA : SExpr := (SExpr.var "u").xor ((SExpr.var "w").xor
                        (SExpr.mul (SExpr.var "u") (SExpr.var "v")))
abbrev eC : SExpr := (SExpr.var "w").xor (SExpr.mul (SExpr.var "u") (SExpr.var "v"))
abbrev eB_uma : SExpr := (SExpr.var "v").xor ((SExpr.var "u").xor
                            ((SExpr.var "w").xor (SExpr.mul (SExpr.var "u") (SExpr.var "v"))))
abbrev eB_inv : SExpr := (SExpr.var "v").xor ((SExpr.var "w").xor
                            (SExpr.mul (SExpr.var "u") (SExpr.var "v")))

theorem uma_binders : shUMAReq.binders
    = [("u", some (.lit 2)), ("v", some (.lit 2)), ("w", some (.lit 2))] := rfl
theorem uma_assumes : shUMAReq.assumes
    = some { ket := .w (.tensor (.tensor (.ketE (.var "u") (.one .q (.var "a")))
                                         (.ketE (.var "v") (.one .q (.var "b"))))
                                (.ketE (.var "w") (.one .q (.var "cw")))) } := rfl
theorem uma_ensures : shUMAReq.ensures
    = some { ket := .w (.tensor (.tensor (.ketE eA (.one .q (.var "a")))
                                         (.ketE eB_uma (.one .q (.var "b"))))
                                (.ketE eC (.one .q (.var "cw")))) } := rfl
theorem majinv_ensures : shMAJinvReq.ensures
    = some { ket := .w (.tensor (.tensor (.ketE eA (.one .q (.var "a")))
                                         (.ketE eB_inv (.one .q (.var "b"))))
                                (.ketE eC (.one .q (.var "cw")))) } := rfl
theorem majinv_binders : shMAJinvReq.binders = shUMAReq.binders := rfl
theorem majinv_assumes : shMAJinvReq.assumes = shUMAReq.assumes := rfl

theorem uma_lower (dim A B CW off : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("a",A),("b",B),("cw",CW)]
        (Circ.call "UMA" [GExpr.var "a", GExpr.var "b", GExpr.var "cw"] MapExpr.idM)).toBaseCom
          [] dim [("a",A),("b",B),("cw",CW)] off
      = some (Com.useq (Com.embedU (BaseUCom.CCX (off+A) (off+B) (off+CW)))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+CW) (off+A)))
                          (Com.embedU (BaseUCom.CNOT (off+A) (off+B))))) := rfl
theorem majinv_lower (dim A B CW off : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("a",A),("b",B),("cw",CW)]
        (Circ.call "MAJinv" [GExpr.var "a", GExpr.var "b", GExpr.var "cw"] MapExpr.idM)).toBaseCom
          [] dim [("a",A),("b",B),("cw",CW)] off
      = some (Com.useq (Com.embedU (BaseUCom.CCX (off+A) (off+B) (off+CW)))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+CW) (off+A)))
                          (Com.embedU (BaseUCom.CNOT (off+CW) (off+B))))) := rfl

/-! ### two value lemmas — reusable for every `⊕`/`*` ensures in the corpus -/

theorem val_xor (de : DefEnv) (fuel : Nat) (c : Ctx) (X Y : SExpr) :
    toN (SExpr.evalF de fuel c (SExpr.xor X Y))
      = Nat.xor (toN (SExpr.evalF de fuel c X)) (toN (SExpr.evalF de fuel c Y)) := by
  simp only [SExpr.evalF]; exact toN_natCast _

theorem val_mul_var (de : DefEnv) (fuel : Nat) (c : Ctx) (ju jv : Nat)
    (hu : c.lookupVar "u" = (ju:ℂ)) (hv : c.lookupVar "v" = (jv:ℂ)) :
    toN (SExpr.evalF de fuel c (SExpr.mul (.var "u") (.var "v"))) = ju * jv := by
  simp only [SExpr.evalF, hu, hv]
  norm_num [toN, toI]
  rw [← Nat.cast_mul, Int.floor_natCast, Int.toNat_natCast]

theorem val_var (de : DefEnv) (fuel : Nat) (c : Ctx) (s : String) (j : Nat)
    (h : c.lookupVar s = (j:ℂ)) : toN (SExpr.evalF de fuel c (SExpr.var s)) = j := by
  simp only [SExpr.evalF, h]; exact toN_natCast _

set_option maxHeartbeats 2000000 in
theorem uma_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim A B CW : Nat)
    (hA : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF de fuel
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "a")) = A)
    (hB : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF de fuel
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "b")) = B)
    (hC : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF de fuel
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "cw")) = CW)
    (hAd : A < dim) (hBd : B < dim) (hCd : CW < dim)
    (hAB : A ≠ B) (hAC : A ≠ CW) (hBC : B ≠ CW) :
    specTriple shUMAReq de fuel c dim
      (Com.useq (Com.embedU (BaseUCom.CCX A B CW))
        (Com.useq (Com.embedU (BaseUCom.CNOT CW A))
                  (Com.embedU (BaseUCom.CNOT A B)))) := by
  refine specTriple_of_basis_relabel shUMAReq de fuel c dim _ _ _
    (fun c' =>
      setAt (setAt (setAt (fun _ => false)
        A (Nat.testBit (toN (SExpr.evalF de fuel c' eA)) 0))
        B (Nat.testBit (toN (SExpr.evalF de fuel c' eB_uma)) 0))
        CW (Nat.testBit (toN (SExpr.evalF de fuel c' eC)) 0))
    uma_assumes uma_ensures rfl rfl ?_
  rw [uma_binders]
  intro ju hju jv hjv jw hjw
  have hlit2 : ∀ (cx : Ctx), toN (SExpr.evalF de fuel cx (SExpr.lit 2)) = 2 := by
    intro cx; simp [SExpr.evalF, toN, toI]
  rw [hlit2] at hju hjv hjw
  set cc := ((c.withVar "u" (ju:ℂ)).withVar "v" (jv:ℂ)).withVar "w" (jw:ℂ) with hcc
  have hlu : cc.lookupVar "u" = (ju:ℂ) := by rw [hcc]; rfl
  have hlv : cc.lookupVar "v" = (jv:ℂ) := by rw [hcc]; rfl
  have hlw : cc.lookupVar "w" = (jw:ℂ) := by rw [hcc]; rfl
  have hu := val_var de fuel cc "u" ju hlu
  have hv := val_var de fuel cc "v" jv hlv
  have hw := val_var de fuel cc "w" jw hlw
  -- the three ensures VALUES
  have vC : toN (SExpr.evalF de fuel cc eC) = Nat.xor jw (ju * jv) := by
    rw [val_xor, hw, val_mul_var de fuel cc ju jv hlu hlv]
  have vA : toN (SExpr.evalF de fuel cc eA) = Nat.xor ju (Nat.xor jw (ju * jv)) := by
    rw [val_xor, hu, vC]
  have vB : toN (SExpr.evalF de fuel cc eB_uma)
      = Nat.xor jv (Nat.xor ju (Nat.xor jw (ju * jv))) := by
    rw [val_xor, hv, vA]
  have hwa : Band.wires de fuel cc (Band.one Space.q (SExpr.var "a")) = [A] := by
    simp [Band.wires, hcc, hA]
  have hwb : Band.wires de fuel cc (Band.one Space.q (SExpr.var "b")) = [B] := by
    simp [Band.wires, hcc, hB]
  have hwc : Band.wires de fuel cc (Band.one Space.q (SExpr.var "cw")) = [CW] := by
    simp [Band.wires, hcc, hC]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwa, hwb, hwc, List.zipIdx, List.map, List.cons_append,
               List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨hAd, by simp [setAt, hAB, hAC]⟩
    · exact ⟨hBd, by simp [setAt, hBC]⟩
    · exact ⟨hCd, by simp [setAt]⟩
  · have hin : basisOf de fuel cc
        ((Writer.tensor (.ketE (.var "u") (.one .q (.var "a")))
                        (.ketE (.var "v") (.one .q (.var "b")))).tensor
          (.ketE (.var "w") (.one .q (.var "cw")))) (fun _ => false)
        = setAt (setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0))
                CW (Nat.testBit jw 0) := by
      simp [basisOf, writeBits, hwa, hwb, hwc, hu, hv, hw, List.zipIdx]
    rw [hin]
    simp only [vA, vB, vC]
    show c_eval (Com.embedU (BaseUCom.CNOT A B))
           (c_eval (Com.embedU (BaseUCom.CNOT CW A))
             (c_eval (Com.embedU (BaseUCom.CCX A B CW))
               (f_to_vec dim _ * (f_to_vec dim _)ᴴ))) = _
    set g := setAt (setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0))
               CW (Nat.testBit jw 0) with hgd
    rw [c_eval_ccx_basis dim A B CW hAd hBd hCd hAB hAC hBC g]
    set f1 := update g CW (xor (g CW) (g A && g B)) with hf1
    rw [c_eval_cx_basis dim CW A hCd hAd (Ne.symm hAC) f1]
    set f2 := update f1 A (xor (f1 A) (f1 CW)) with hf2
    rw [c_eval_cx_basis dim A B hAd hBd hAB f2]
    have hfin : update f2 B (xor (f2 B) (f2 A))
        = setAt (setAt (setAt (fun _ => false)
            A (Nat.testBit (Nat.xor ju (Nat.xor jw (ju*jv))) 0))
            B (Nat.testBit (Nat.xor jv (Nat.xor ju (Nat.xor jw (ju*jv)))) 0))
            CW (Nat.testBit (Nat.xor jw (ju*jv)) 0) := by
      have cu : ju = 0 ∨ ju = 1 := by omega
      have cv : jv = 0 ∨ jv = 1 := by omega
      have cw2 : jw = 0 ∨ jw = 1 := by omega
      funext k
      simp only [hf2, hf1, hgd, update, setAt]
      rcases cu with rfl|rfl <;> rcases cv with rfl|rfl <;> rcases cw2 with rfl|rfl <;>
        by_cases h0 : k = A <;> by_cases h1 : k = B <;> by_cases h2 : k = CW <;>
        simp_all [hAB, hAC, hBC, Ne.symm hAB, Ne.symm hAC, Ne.symm hBC] <;> try decide
    rw [hfin]
    rfl

set_option maxHeartbeats 2000000 in
theorem majinv_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim A B CW : Nat)
    (hA : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF de fuel
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "a")) = A)
    (hB : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF de fuel
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "b")) = B)
    (hC : ∀ z1 z2 z3 : ℂ, toN (SExpr.evalF de fuel
            (((c.withVar "u" z1).withVar "v" z2).withVar "w" z3) (SExpr.var "cw")) = CW)
    (hAd : A < dim) (hBd : B < dim) (hCd : CW < dim)
    (hAB : A ≠ B) (hAC : A ≠ CW) (hBC : B ≠ CW) :
    specTriple shMAJinvReq de fuel c dim
      (Com.useq (Com.embedU (BaseUCom.CCX A B CW))
        (Com.useq (Com.embedU (BaseUCom.CNOT CW A))
                  (Com.embedU (BaseUCom.CNOT CW B)))) := by
  refine specTriple_of_basis_relabel shMAJinvReq de fuel c dim _ _ _
    (fun c' =>
      setAt (setAt (setAt (fun _ => false)
        A (Nat.testBit (toN (SExpr.evalF de fuel c' eA)) 0))
        B (Nat.testBit (toN (SExpr.evalF de fuel c' eB_inv)) 0))
        CW (Nat.testBit (toN (SExpr.evalF de fuel c' eC)) 0))
    majinv_assumes majinv_ensures rfl rfl ?_
  rw [majinv_binders]
  intro ju hju jv hjv jw hjw
  have hlit2 : ∀ (cx : Ctx), toN (SExpr.evalF de fuel cx (SExpr.lit 2)) = 2 := by
    intro cx; simp [SExpr.evalF, toN, toI]
  rw [hlit2] at hju hjv hjw
  set cc := ((c.withVar "u" (ju:ℂ)).withVar "v" (jv:ℂ)).withVar "w" (jw:ℂ) with hcc
  have hlu : cc.lookupVar "u" = (ju:ℂ) := by rw [hcc]; rfl
  have hlv : cc.lookupVar "v" = (jv:ℂ) := by rw [hcc]; rfl
  have hlw : cc.lookupVar "w" = (jw:ℂ) := by rw [hcc]; rfl
  have hu := val_var de fuel cc "u" ju hlu
  have hv := val_var de fuel cc "v" jv hlv
  have hw := val_var de fuel cc "w" jw hlw
  -- the three ensures VALUES
  have vC : toN (SExpr.evalF de fuel cc eC) = Nat.xor jw (ju * jv) := by
    rw [val_xor, hw, val_mul_var de fuel cc ju jv hlu hlv]
  have vA : toN (SExpr.evalF de fuel cc eA) = Nat.xor ju (Nat.xor jw (ju * jv)) := by
    rw [val_xor, hu, vC]
  have vB : toN (SExpr.evalF de fuel cc eB_inv)
      = Nat.xor jv (Nat.xor jw (ju * jv)) := by
    rw [val_xor, hv, vC]
  have hwa : Band.wires de fuel cc (Band.one Space.q (SExpr.var "a")) = [A] := by
    simp [Band.wires, hcc, hA]
  have hwb : Band.wires de fuel cc (Band.one Space.q (SExpr.var "b")) = [B] := by
    simp [Band.wires, hcc, hB]
  have hwc : Band.wires de fuel cc (Band.one Space.q (SExpr.var "cw")) = [CW] := by
    simp [Band.wires, hcc, hC]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwa, hwb, hwc, List.zipIdx, List.map, List.cons_append,
               List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨hAd, by simp [setAt, hAB, hAC]⟩
    · exact ⟨hBd, by simp [setAt, hBC]⟩
    · exact ⟨hCd, by simp [setAt]⟩
  · have hin : basisOf de fuel cc
        ((Writer.tensor (.ketE (.var "u") (.one .q (.var "a")))
                        (.ketE (.var "v") (.one .q (.var "b")))).tensor
          (.ketE (.var "w") (.one .q (.var "cw")))) (fun _ => false)
        = setAt (setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0))
                CW (Nat.testBit jw 0) := by
      simp [basisOf, writeBits, hwa, hwb, hwc, hu, hv, hw, List.zipIdx]
    rw [hin]
    simp only [vA, vB, vC]
    show c_eval (Com.embedU (BaseUCom.CNOT CW B))
           (c_eval (Com.embedU (BaseUCom.CNOT CW A))
             (c_eval (Com.embedU (BaseUCom.CCX A B CW))
               (f_to_vec dim _ * (f_to_vec dim _)ᴴ))) = _
    set g := setAt (setAt (setAt (fun _ => false) A (Nat.testBit ju 0)) B (Nat.testBit jv 0))
               CW (Nat.testBit jw 0) with hgd
    rw [c_eval_ccx_basis dim A B CW hAd hBd hCd hAB hAC hBC g]
    set f1 := update g CW (xor (g CW) (g A && g B)) with hf1
    rw [c_eval_cx_basis dim CW A hCd hAd (Ne.symm hAC) f1]
    set f2 := update f1 A (xor (f1 A) (f1 CW)) with hf2
    rw [c_eval_cx_basis dim CW B hCd hBd hBC.symm f2]
    have hfin : update f2 B (xor (f2 B) (f2 CW))
        = setAt (setAt (setAt (fun _ => false)
            A (Nat.testBit (Nat.xor ju (Nat.xor jw (ju*jv))) 0))
            B (Nat.testBit (Nat.xor jv (Nat.xor jw (ju*jv))) 0))
            CW (Nat.testBit (Nat.xor jw (ju*jv)) 0) := by
      have cu : ju = 0 ∨ ju = 1 := by omega
      have cv : jv = 0 ∨ jv = 1 := by omega
      have cw2 : jw = 0 ∨ jw = 1 := by omega
      funext k
      simp only [hf2, hf1, hgd, update, setAt]
      rcases cu with rfl|rfl <;> rcases cv with rfl|rfl <;> rcases cw2 with rfl|rfl <;>
        by_cases h0 : k = A <;> by_cases h1 : k = B <;> by_cases h2 : k = CW <;>
        simp_all [hAB, hAC, hBC, Ne.symm hAB, Ne.symm hAC, Ne.symm hBC] <;> try decide
    rw [hfin]
    rfl


/-! ## §N ★★★★★★ THE VERIFIED ARITHMETIC LAYER, SPEAKING ON THE CORPUS RAIL

⚠⚠ **DO NOT RE-PROVE THE ADDER.**  `FormalRV/Arithmetic/Cuccaro/` already carries the semantic
correctness of the previous design's Vanilla Shor arithmetic, and it is the SAME CIRCUIT this file's
`.prog` describes:

| `50_Shor.prog`                                    | `FormalRV/Arithmetic/Cuccaro/`                |
|---------------------------------------------------|-----------------------------------------------|
| `MAJ(a,b,cw) = CX(cw,b); CX(cw,a); CCX(a,b,cw)`   | `cuccaro_MAJ a b c` — VERBATIM                |
| `majChain(n, base)` (`headfirst`, right-nested)    | `cuccaro_maj_chain n q_start`                 |
| `umaChainRev(n, base)` (descending)                | `cuccaro_uma_chain_reverse n q_start`         |
| `adder(n, base) = majChain ⨾ umaChainRev`          | `cuccaro_n_bit_adder_full n q_start`          |

`cuccaro_adder_correct` gives `(a + b) % 2^bits` on the target register, with the read register
preserved and the carry restored (`cuccaro_adder_correct_full`).  `BasisRail` §12's
`c_eval_gateCom` carries that from `Gate.applyNat` onto `c_eval`, because the two layers already
agree on the basis action — `Gate.applyNat (CX c t) f = update f t (xor (f t) (f c))` IS
`c_eval_cx_basis`'s right-hand side.

★ SO THE `adder` ROW'S REMAINING JOB IS **SHAPE, NOT SEMANTICS**: an induction relating the
lowering of `Circ`'s `unrollHead` / `unrollDown` to `cuccaro_maj_chain` /
`cuccaro_uma_chain_reverse`'s recursion, and then §9e's strided-band reader to move between
`cuccaro_target_val` and `|·⟩_q[base+1, base + 2*n : 2)`.  That is the next row, and it is bounded.

⚠ NOT YET DONE, stated so it cannot be read as more than it is: the theorem below is the
ARITHMETIC half on the rail at an ARBITRARY well-typed `dim`.  It is not yet bound to
`maAdderReq`/`shAdderReq`'s parse — no `_lower` pin connects `Circ.call "adder"` to
`cuccaro_n_bit_adder_full` yet, so this closes NO row and is not counted as one. -/

theorem cuccaro_meets_the_corpus_rail (bits q_start a b dim : Nat)
    (ha : a < 2 ^ bits) (hb : b < 2 ^ bits)
    (hwt : Gate.WellTyped dim (cuccaro_n_bit_adder_full bits q_start)) :
    c_eval (gateCom dim (cuccaro_n_bit_adder_full bits q_start))
        (pureOf dim (cuccaro_input_F q_start false a b))
      = pureOf dim (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (cuccaro_input_F q_start false a b))
    ∧ cuccaro_target_val bits q_start
        (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (cuccaro_input_F q_start false a b)) = (a + b) % 2 ^ bits
    ∧ cuccaro_read_val bits q_start
        (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (cuccaro_input_F q_start false a b)) = a :=
  ⟨c_eval_gateCom _ hwt _,
   cuccaro_adder_correct bits q_start a b ha hb,
   (cuccaro_adder_correct_full bits q_start a b ha hb).2.2.1⟩

/-! ### the SHAPE half, for the forward chain

★ §12 gave the semantics; this gives the shape.  `majChain`'s body is `for 0 ≤ k < n headfirst`,
which `elab_forRangeH` makes `unrollHead` by `rfl`, and `unrollHead_succ` peels the FRONT with a
SHIFTED body — exactly `cuccaro_maj_chain (n+1) q = MAJ q ⨾ cuccaro_maj_chain n (q+2)`.  The shift
`q ↦ q+2` is the only content. -/

/-- ★★★★★ **THE CORPUS'S `majChain` RECURSION *IS* `cuccaro_maj_chain`'s** — the `q ↦ q+2` shift
    of the head peel is `k ↦ k+1` of the trip index. -/
theorem cuccaro_maj_chain_eq_headGate :
    ∀ (n q : Nat),
      cuccaro_maj_chain n q
        = headGate (fun k => cuccaro_MAJ (q + 2*k) (q + 2*k + 1) (q + 2*k + 2)) n := by
  intro n
  induction n with
  | zero => intro q; rfl
  | succ m ih =>
      intro q
      have hfun : (fun k => cuccaro_MAJ (q + 2*(k+1)) (q + 2*(k+1) + 1) (q + 2*(k+1) + 2))
                = (fun k => cuccaro_MAJ ((q+2) + 2*k) ((q+2) + 2*k + 1) ((q+2) + 2*k + 2)) := by
        funext k
        have e : q + 2*(k+1) = (q+2) + 2*k := by omega
        rw [e]
      show Gate.seq (cuccaro_MAJ q (q+1) (q+2)) (cuccaro_maj_chain m (q+2))
          = Gate.seq (cuccaro_MAJ (q + 2*0) (q + 2*0 + 1) (q + 2*0 + 2))
              (headGate (fun k => cuccaro_MAJ (q + 2*(k+1)) (q + 2*(k+1) + 1) (q + 2*(k+1) + 2)) m)
      rw [hfun, ← ih (q+2)]
      norm_num

/-- ★★★★★ **THE CORPUS'S `umaChainRev` RECURSION *IS* `cuccaro_uma_chain_reverse`'s.** -/
theorem cuccaro_uma_chain_reverse_eq_downGate :
    ∀ (n q : Nat),
      cuccaro_uma_chain_reverse n q
        = downGate (fun k => cuccaro_UMA (q + 2*k) (q + 2*k + 1) (q + 2*k + 2)) Gate.I n := by
  intro n
  induction n with
  | zero => intro q; rfl
  | succ m ih =>
      intro q
      have hfun : (fun k => cuccaro_UMA (q + 2*(k+1)) (q + 2*(k+1) + 1) (q + 2*(k+1) + 2))
                = (fun k => cuccaro_UMA ((q+2) + 2*k) ((q+2) + 2*k + 1) ((q+2) + 2*k + 2)) := by
        funext k
        have e : q + 2*(k+1) = (q+2) + 2*k := by omega
        rw [e]
      rw [downGate_succ_outer, hfun, ← ih (q+2)]
      show Gate.seq (cuccaro_uma_chain_reverse m (q+2)) (cuccaro_UMA q (q+1) (q+2))
          = Gate.seq (cuccaro_uma_chain_reverse m (q+2))
              (cuccaro_UMA (q + 2*0) (q + 2*0 + 1) (q + 2*0 + 2))
      norm_num

/-! the two cell call-terms, named once -/

/-! ### ★★★★★★ THE PINS, **ENV- AND ARG-GENERAL** — what a COMPOSITE can actually quote

⚠ A pin stated at ONE env and ONE arg spelling is unusable inside a composite.  When `condAdd`
inlines, `elabAt` literalises its arguments (`elab_call_idM`), so the inner call reads
`call "adder" [lit bits, lit B]` — not `[var "n", var "base"]` — and it is elaborated in
**condAdd's** env, not `[("n", N), ("base", B)]`.  Neither matches the pin as first written.

★ The fix costs nothing, because `elabAt` literalises the arguments IMMEDIATELY: two calls whose
args EVALUATE the same in their own envs reduce to the same term in one step.  So a pin stated at
LITERAL args and an ARBITRARY env is defeq to every spelling of the same call, and each
originally-stated pin below is now literally `pin_G … _ _` — one derivation, quoted twice.

⚠ The one place this does NOT paper over is `0 + k`: `Nat.add 0 k` does not reduce at a symbolic
`k`, so a chain pin must be stated with the `0 + k` the unroller actually emits. -/

abbrev litTriple (a : Nat) : List GExpr := [GExpr.lit a, GExpr.lit (a+1), GExpr.lit (a+2)]

theorem majCell_lower_G (dim a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env
        (Circ.call "MAJ" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_MAJ a (a+1) (a+2))) := by
  have h : (FormalRV.QParam.elabAt shGadgets [] (F+4) env
      (Circ.call "MAJ" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+(a+1))))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+a)))
                 (Com.embedU (BaseUCom.CCX (0+a) (0+(a+1)) (0+(a+2)))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

theorem umaCell_lower_G (dim a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env
        (Circ.call "UMA" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_UMA a (a+1) (a+2))) := by
  have h : (FormalRV.QParam.elabAt shGadgets [] (F+4) env
      (Circ.call "UMA" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CCX (0+a) (0+(a+1)) (0+(a+2))))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+a)))
                 (Com.embedU (BaseUCom.CNOT (0+a) (0+(a+1)))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

/-! ## the CHAIN pins -/

theorem majChain_unroll_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollHead
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env)
          (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain N B)) := by
  rw [toBaseCom_unrollHead_gate [] venv 0 N _
        (fun k => cuccaro_MAJ (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => by simpa using majCell_lower_G dim (B + 2*(0+k)) F _ venv),
      cuccaro_maj_chain_eq_headGate N B]

theorem umaChainRev_unroll_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env)
          (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) := by
  show (FormalRV.QParam.downFrom _ Circ.skip N).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_downFrom_gate [] venv 0 _
        (fun k => cuccaro_UMA (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => umaCell_lower_G dim (B + 2*k) F _ venv) N Circ.skip Gate.I rfl,
      cuccaro_uma_chain_reverse_eq_downGate N B]

theorem majChain_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "majChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain N B)) :=
  majChain_unroll_lower_G dim N B (F+2) env venv

theorem umaChainRev_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "umaChainRev" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) :=
  umaChainRev_unroll_lower_G dim N B (F+2) env venv

theorem adder_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "adder" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_n_bit_adder_full N B)) := by
  show (match (FormalRV.QParam.unrollHead
                 (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env)
                   (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toBaseCom
                     [] dim venv 0,
               (FormalRV.QParam.unrollDown
                 (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env)
                   (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N).toBaseCom
                     [] dim venv 0 with
         | some x, some y => some (Com.useq x y)
         | _, _ => none) = _
  rw [majChain_unroll_lower_G dim N B F env venv, umaChainRev_unroll_lower_G dim N B F env venv]
  rfl


abbrev cellArgs : List GExpr :=
  [GExpr.add (GExpr.var "base") (GExpr.mul (GExpr.lit 2) (GExpr.var "k")),
   GExpr.add (GExpr.add (GExpr.var "base") (GExpr.mul (GExpr.lit 2) (GExpr.var "k"))) (GExpr.lit 1),
   GExpr.add (GExpr.add (GExpr.var "base") (GExpr.mul (GExpr.lit 2) (GExpr.var "k"))) (GExpr.lit 2)]

/-- ⚠ FUEL-GENERALISED at `F+4` — the body is `seq _ (seq _ _)`, so four `+1`s are needed before
    every leaf literalises.  A cell lemma at a LITERAL fuel cannot be reused inside a composite,
    which is the `gidneyForward` lesson. -/
theorem majCell_lower (dim N B k F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) [("k", k), ("n", N), ("base", B)]
        (Circ.call "MAJ" cellArgs MapExpr.idM)).toBaseCom [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_MAJ (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))) :=
  majCell_lower_G dim (B + 2*k) F _ _

theorem umaCell_lower (dim N B k F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) [("k", k), ("n", N), ("base", B)]
        (Circ.call "UMA" cellArgs MapExpr.idM)).toBaseCom [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_UMA (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))) :=
  umaCell_lower_G dim (B + 2*k) F _ _

/-! ### the chain lowerings, FUEL-GENERALISED so both callers can use them -/

theorem majChain_unroll_lower (dim N B F : Nat) :
    (FormalRV.QParam.unrollHead
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) [("k", 0+k), ("n", N), ("base", B)]
          (Circ.call "MAJ" cellArgs MapExpr.idM)) N).toBaseCom [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_maj_chain N B)) :=
  majChain_unroll_lower_G dim N B F _ _

theorem umaChainRev_unroll_lower (dim N B F : Nat) :
    (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) [("k", k), ("n", N), ("base", B)]
          (Circ.call "UMA" cellArgs MapExpr.idM)) N).toBaseCom [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) :=
  umaChainRev_unroll_lower_G dim N B F _ _

/-- ★★★★★ the pin, FUEL-GENERAL.  A COMPOSITE gadget hands its inner calls whatever fuel is left
    over, never the literal `8`, so every pin a composite quotes has to stay open in `F`.
    ⚠ Nothing in the proof changed — the reduction was structural in the fuel all along; the literal
    `8` was an accident of how the first row was written, not a constraint. -/
theorem adder_lower_F (dim N B F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) [("n", N), ("base", B)]
        (Circ.call "adder" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_n_bit_adder_full N B)) :=
  adder_lower_G dim N B F _ _

/-- the literal-fuel pin the existing rows quote, as `F = 0` of the general one. -/
theorem adder_lower (dim N B : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
        (Circ.call "adder" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_n_bit_adder_full N B)) := adder_lower_F dim N B 0

/-- ★★★★★★ **`50_Shor.prog`'s `majChain` IS THE VERIFIED `cuccaro_maj_chain`.** -/
theorem majChain_lower_F (dim N B F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) [("n", N), ("base", B)]
        (Circ.call "majChain" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_maj_chain N B)) :=
  majChain_lower_G dim N B F _ _

theorem majChain_lower (dim N B : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
        (Circ.call "majChain" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_maj_chain N B)) := majChain_lower_F dim N B 0

/-- ★★★★★★ **…and `umaChainRev` IS `cuccaro_uma_chain_reverse`.** -/
theorem umaChainRev_lower_F (dim N B F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) [("n", N), ("base", B)]
        (Circ.call "umaChainRev" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) :=
  umaChainRev_lower_G dim N B F _ _

theorem umaChainRev_lower (dim N B : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
        (Circ.call "umaChainRev" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) := umaChainRev_lower_F dim N B 0

/-! ### §N.2 THE WRITER SIDE — the corpus's `assumes` assignment IS Cuccaro's input encoding

⚠ This is the half `adder_lower` does NOT give.  `adder`'s `assumes` is a left-associated TENSOR of
three writers — `|0⟩_q[base]`, `|v⟩_q[base+1, base+2n : 2)`, `|u⟩_q[base+2, base+2n+1 : 2)` — and
`basisOf (.tensor l r) f = basisOf r (basisOf l f)`, so reading a wire back means knowing which
band owns it.  §9e's `writeBits_stride_at` / `_off` are exactly that, and no further machinery is
needed.

★ THE ENCODINGS ALREADY AGREE, which is the whole reason this is short: `cuccaro_input_F` puts the
carry at offset `0`, `b` on the ODD offsets and `a` on the EVEN ones.  So Cuccaro's `b` is the
corpus's `v` and Cuccaro's `a` is the corpus's `u`, wire for wire.

⚠ `u < 2^n` and `v < 2^n` — the block's own binder bounds — are load-bearing OFF the band: past
`base + 2*n` the corpus writes nothing (`false`) while `cuccaro_input_F` still reads
`v.testBit ((i-1)/2)`, and only the bound makes those agree.
⚠ `omega` does the parity/range arithmetic because the stride is the LITERAL `2`; at a symbolic
stride it could not (see §9e). -/

/-! ## the three bands of `adder`, as wire lists -/

/-- ★ the carry wire.  Since §9e's `wires_one_q` this is a COROLLARY, not a second derivation. -/
theorem wires_carry (de : DefEnv) (F : Nat) (c : Ctx) (B : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ)) :
    Band.wires de F c (Band.one Space.q (SExpr.var "base")) = [B] :=
  wires_one_q de F c _ B hb

theorem wires_odd (de : DefEnv) (F : Nat) (c : Ctx) (B N : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.add (SExpr.var "base") (SExpr.lit 1))
          (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n")))
          (SExpr.lit 2))
      = strideWires (B+1) 2 N := by
  rw [wires_strided_q de F c _ _ _ (B+1) (B+2*N) 2
        (valN_add _ _ _ _ _ B 1 hb (valN_lit _ _ _ _))
        (valN_add _ _ _ _ _ B (2*N) hb (valN_mul _ _ _ _ _ 2 N (valN_lit _ _ _ _) hn))
        (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_even (de : DefEnv) (F : Nat) (c : Ctx) (B N : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.add (SExpr.var "base") (SExpr.lit 2))
          (SExpr.add (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n")))
            (SExpr.lit 1))
          (SExpr.lit 2))
      = strideWires (B+2) 2 N := by
  rw [wires_strided_q de F c _ _ _ (B+2) (B+2*N+1) 2
        (valN_add _ _ _ _ _ B 2 hb (valN_lit _ _ _ _))
        (valN_add _ _ _ _ _ (B+2*N) 1
          (valN_add _ _ _ _ _ B (2*N) hb (valN_mul _ _ _ _ _ 2 N (valN_lit _ _ _ _) hn))
          (valN_lit _ _ _ _))
        (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

/-! ## ★★★★★★ the corpus's `assumes` assignment IS Cuccaro's input encoding -/

theorem adder_basisOf (de : DefEnv) (F : Nat) (c : Ctx) (B N u v : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ))
    (hu : SExpr.evalF de F c (SExpr.var "u") = (u : ℂ))
    (hv : SExpr.evalF de F c (SExpr.var "v") = (v : ℂ))
    (hul : u < 2^N) (hvl : v < 2^N) :
    basisOf de F c
        (Writer.tensor
          (Writer.tensor (Writer.ketConst false (Band.one Space.q (SExpr.var "base")))
            (Writer.ketE (SExpr.var "v")
              (Band.strided Space.q (SExpr.add (SExpr.var "base") (SExpr.lit 1))
                (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n")))
                (SExpr.lit 2))))
          (Writer.ketE (SExpr.var "u")
            (Band.strided Space.q (SExpr.add (SExpr.var "base") (SExpr.lit 2))
              (SExpr.add (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n")))
                (SExpr.lit 1))
              (SExpr.lit 2))))
        (fun _ => false)
      = cuccaro_input_F B false u v := by
  funext w
  show writeBits (Band.wires de F c _) (toN (SExpr.evalF de F c (SExpr.var "u")))
        (writeBits (Band.wires de F c _) (toN (SExpr.evalF de F c (SExpr.var "v")))
          ((Band.wires de F c _).foldl (fun g q => setAt g q false) (fun _ => false))) w = _
  rw [wires_carry de F c B hb, wires_odd de F c B N hb hn, wires_even de F c B N hb hn,
      valN_toN hu, valN_toN hv]
  -- the carry wire's write is the only non-band one
  show writeBits (strideWires (B+2) 2 N) u
        (writeBits (strideWires (B+1) 2 N) v (setAt (fun _ => false) B false)) w = _
  have hzero : setAt (fun _ => false) B false = (fun _ => false) := by
    funext x; simp [setAt]
  rw [hzero]
  unfold cuccaro_input_F
  by_cases hlt : w < B
  · rw [if_pos hlt]
    rw [writeBits_stride_off (B+2) 2 u N _ w (fun i _ => by omega),
        writeBits_stride_off (B+1) 2 v N _ w (fun i _ => by omega)]
  · rw [if_neg hlt]
    simp only []
    by_cases hi0 : w - B = 0
    · rw [if_pos hi0]
      rw [writeBits_stride_off (B+2) 2 u N _ w (fun i _ => by omega),
          writeBits_stride_off (B+1) 2 v N _ w (fun i _ => by omega)]
    · rw [if_neg hi0]
      by_cases hpar : (w - B) % 2 = 1
      · -- ODD offset: the `v` band, if in range
        rw [if_pos hpar]
        rw [writeBits_stride_off (B+2) 2 u N _ w (fun i _ => by omega)]
        by_cases hrange : (w - B - 1)/2 < N
        · have hw : w = (B+1) + 2 * ((w - B - 1)/2) := by omega
          rw [hw, writeBits_stride_at (B+1) 2 v (by omega) N _ ((w - B - 1)/2) hrange]
          congr 1
          omega
        · rw [writeBits_stride_off (B+1) 2 v N _ w (fun i hi => by omega),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hvl (Nat.pow_le_pow_right (by omega)
                (by omega)))]
      · -- EVEN offset: the `u` band, if in range
        rw [if_neg hpar]
        by_cases hrange : (w - B - 2)/2 < N
        · have hw : w = (B+2) + 2 * ((w - B - 2)/2) := by omega
          rw [hw, writeBits_stride_at (B+2) 2 u (by omega) N _ ((w - B - 2)/2) hrange]
          congr 1
          omega
        · rw [writeBits_stride_off (B+2) 2 u N _ w (fun i hi => by omega),
              writeBits_stride_off (B+1) 2 v N _ w (fun i hi => by omega),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hul (Nat.pow_le_pow_right (by omega)
                (by omega)))]



/-! ## §N.3 ★★★★★★ **THE `adder` ROW** — closed almost entirely out of existing proofs

    ✅ CIRCUIT    `adder_lower`          the parse IS `cuccaro_n_bit_adder_full`
    ✅ SEMANTICS  `c_eval_gateCom` (§12)  `Gate.applyNat` facts become `c_eval` facts
    ✅ ASSUMES    `adder_basisOf`        the parsed assignment IS `cuccaro_input_F`
    ✅ ENSURES    `cuccaro_adder_correct_full` + `cuccaro_{target,read}_val_testBit`

★ The three `ensures` cell families come straight off the shelf: the CARRY wire from
`cuccaro_adder_correct_full`'s fourth conjunct, the SUM band from `cuccaro_target_val_testBit`
composed with `cuccaro_target_val … = (u+v) % 2^n`, and the READ band from
`cuccaro_read_val_testBit` composed with `cuccaro_read_val … = u`.  **No arithmetic is proved
here** — the row is an assembly.

⚠ `underBinders` at TWO binders costs one extra `intro` pair and nothing else; the bounds it
hands over (`ju, jv < 2^n`) are exactly what `adder_basisOf` needs off the band. -/

/-! ## the pins -/

theorem adder_binders : shAdderReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "n"))), ("v", some (SExpr.pow (.lit 2) (.var "n")))] :=
  rfl

theorem adder_assumes : shAdderReq.assumes
    = some { ket := .w (Writer.tensor
        (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
          (Writer.ketE (.var "v")
            (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
              (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
        (Writer.ketE (.var "u")
          (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
            (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
            (.lit 2)))) } := rfl

theorem adder_ensures : shAdderReq.ensures
    = some { ket := .w (Writer.tensor
        (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
          (Writer.ketE (SExpr.mod (SExpr.add (.var "u") (.var "v")) (SExpr.pow (.lit 2) (.var "n")))
            (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
              (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
        (Writer.ketE (.var "u")
          (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
            (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
            (.lit 2)))) } := rfl

/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem adder_correct (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple shAdderReq shDefs F c dim (gateCom dim (cuccaro_n_bit_adder_full N B)) := by
  have hwt : Gate.WellTyped dim (cuccaro_n_bit_adder_full N B) :=
    gate_wellTyped_mono
      (cuccaro_adder_correct_full N B 0 0 (Nat.two_pow_pos N)
        (Nat.two_pow_pos N)).1 (by omega)
  refine specTriple_of_basis_relabel shAdderReq shDefs F c dim _ _ _
    (fun c' => Gate.applyNat (cuccaro_n_bit_adder_full N B)
        (basisOf shDefs F c'
          (Writer.tensor
            (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
              (Writer.ketE (.var "v")
                (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
            (Writer.ketE (.var "u")
              (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
                (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
                (.lit 2)))) (fun _ => false)))
    adder_assumes adder_ensures rfl rfl ?_
  rw [adder_binders]
  intro ju hju jv hjv
  -- the two binder bounds ARE `< 2^N`
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hlb : ∀ (d : Ctx), d = cc → d.lookupVar "base" = (B : ℂ) := by
    intro d hd; rw [hd, hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc
  have hln : ∀ (d : Ctx), d = cc → d.lookupVar "n" = (N : ℂ) := by
    intro d hd; rw [hd, hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have hb : SExpr.evalF shDefs F cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (hlb cc rfl)
  have hn : SExpr.evalF shDefs F cc (SExpr.var "n") = (N : ℂ) :=
    valN_var _ _ _ _ _ (hln cc rfl)
  have hu : SExpr.evalF shDefs F cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : SExpr.evalF shDefs F cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hpow : ∀ (d : Ctx), SExpr.evalF shDefs F d (SExpr.var "n") = (N : ℂ) →
      toN (SExpr.evalF shDefs F d (SExpr.pow (.lit 2) (.var "n"))) = 2^N := by
    intro d hd; exact valN_toN (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) hd)
  have hjuN : ju < 2^N := by
    rw [hpow c (valN_var _ _ _ _ _ hnc)] at hju; exact hju
  have hjvN : jv < 2^N := by
    rw [hpow (c.withVar "u" ((ju : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc))] at hjv
    exact hjv
  -- the assumes assignment IS Cuccaro's input encoding
  have hin := adder_basisOf shDefs F cc B N ju jv hb hn hu hv hjuN hjvN
  set f' := Gate.applyNat (cuccaro_n_bit_adder_full N B) (cuccaro_input_F B false ju jv) with hf'
  have hfull := cuccaro_adder_correct_full N B ju jv hjuN hjvN
  refine ⟨?_, ?_⟩
  · -- the ensures CELLS
    intro p hp
    simp only [writerCells, wires_carry shDefs F cc B hb, wires_odd shDefs F cc B N hb hn,
               wires_even shDefs F cc B N hb hn, List.mem_append] at hp
    have hV : toN (SExpr.evalF shDefs F cc
        (SExpr.mod (SExpr.add (.var "u") (.var "v")) (SExpr.pow (.lit 2) (.var "n"))))
        = (ju + jv) % 2^N :=
      valN_toN (valN_mod _ _ _ _ _ (ju+jv) (2^N)
        (valN_add _ _ _ _ _ ju jv hu hv)
        (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) hn) (Nat.two_pow_pos N))
    simp only [hin]
    rcases hp with (hp | hp) | hp
    · -- the CARRY wire
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by rw [← hf']; exact hfull.2.2.2⟩
    · -- the SUM band
      simp only [hV, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, ← hf']
      have := cuccaro_target_val_testBit N B f' q.2 hlt
      rw [hfull.2.1] at this
      rw [show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega, ← this]
    · -- the READ band, restored
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, ← hf', valN_toN hu]
      have := cuccaro_read_val_testBit N B f' q.2 hlt
      rw [hfull.2.2.1] at this
      rw [show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega, ← this]
  · -- the CHANNEL — §12, verbatim
    exact c_eval_gateCom _ hwt _


/-- ★★★★★★ **THE TWO HALVES MEET** for the Shor adder. -/
theorem adder_meets_its_spec (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
            (Circ.call "adder" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
              [] dim [("n", N), ("base", B)] 0 = some C) :
    specTriple shAdderReq shDefs F c dim C := by
  rw [adder_lower] at hC
  cases hC
  exact adder_correct F c dim N B hnc hbc hdim

/-- ⚠⚠ ANTI-VACUITY: `B + 2*N + 1 ≤ dim` and `hC` discharged together at the SMALLEST legal
    setting (`n = 1`, `base = 0`, `dim = 3`), with `hC` from the corpus's own lowering. -/
theorem adder_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ)) :
    specTriple shAdderReq shDefs F c 3 (gateCom 3 (cuccaro_n_bit_adder_full 1 0)) :=
  adder_meets_its_spec F c 3 1 0 hnc hbc (by omega) _ (adder_lower 3 1 0)


/-! ## §N.4 THE `define` CHAINS — `bit` and `xorN`

★ `xorN` is `50_Shor.prog`'s most-reused `define`: `prepConst`, `prepMasked`, `majChain` and
`umaChainRev` all state an `ensures` in terms of it.  Read through `BasisRail` §8 exactly as
`30_MeasAdder`'s `vCas`/`vFwd` were (`recursive-defines-are-fuel-bounded`).

⚠ THE FUEL IS `F + (k+1)`, NOT `2*k+…`.  `vCas` cost TWO per level because its body nested a
`cxV` call inside the recursive call; `xorN`'s recursive call sits at the SAME depth as its two
`bit` calls, so the bound grows by ONE.  Reading the recurrence off the body is the whole method —
guessing it costs a build.

★ `testBit_xorNN` is what a ROW consumes: the corpus's `ensures` cells are BITWISE, so a value
theorem alone is not enough.  Its proof is the `cuccaro_target_val_testBit` pattern —
`Nat.testBit_two_pow_add_eq` / `_gt` over a value bounded by `2^k`.
⚠ `bitN_xor_eq` is factored out because a `cases Nat.testBit x k` does NOT substitute into a
hypothesis that mentions the same term; splitting in place left four unprovable-looking goals. -/

/-! ## `bit`, for `50_Shor.prog` -/

theorem sh_bit_lookup : shDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem sh_bit_unfold (F : Nat) (c : Ctx) (A K : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "bit" [A, K])
      = SExpr.evalF shDefs F
          { c with vars := [("e", SExpr.evalF shDefs F c A),
                            ("k", SExpr.evalF shDefs F c K)] ++ c.vars }
          (SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2)) := by
  conv_lhs => rw [SExpr.evalF]
  rw [sh_bit_lookup]
  rfl

-- (the docstring for `bitN` went with it.)
-- ⚠⚠ `bitN` and `bit_value_gen` USED TO BE DEFINED HERE.  They moved to
-- `BasisRail` §8a on 2026-08-23 and resolve through this file's `open FormalRV.QParamSpec.BasisRail`
-- — the references below are unchanged.  They were always generic over the `DefEnv` ("one
-- derivation, two files"), and `01_primer`/`20_Grover`/`30_MeasAdder`/`50_Shor` all declare the
-- same `define bit(e, k) = (e >> k) % 2`, so the shared rail is their home.  Keeping them here
-- made them unreachable from `Corpus/Primer/Proof.lean`, which imports Rail and not this file.

/-- ★ `shDefs`'s `bit`, as the general lemma at this file's `DefEnv`. -/
theorem sh_bit_value (F : Nat) (c : Ctx) (A K : SExpr) (a k : Nat)
    (ha : SExpr.evalF shDefs F c A = (a : ℂ))
    (hk : SExpr.evalF shDefs F c K = (k : ℂ)) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "bit" [A, K]) = ((bitN a k : Nat) : ℂ) :=
  bit_value_gen shDefs sh_bit_lookup F c A K a k ha hk

/-! ## `xorN` — the corpus's low-`k` bitwise XOR -/



theorem xorN_lookup : shDefs.find? (fun p => p.1 == "xorN")
    = some ("xorN", { params := ["k","x","y"], body := xorNBody }) := rfl



theorem sh_xorN_unfold (F : Nat) (c : Ctx) (K X Y : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "xorN" [K, X, Y])
      = SExpr.evalF shDefs F
          { c with vars := [("k", SExpr.evalF shDefs F c K),
                            ("x", SExpr.evalF shDefs F c X),
                            ("y", SExpr.evalF shDefs F c Y)] ++ c.vars }
          xorNBody :=
  xorN_unfold_gen shDefs xorN_lookup F c K X Y

/-- ★ `shDefs`'s `xorN`, as the general lemma at this file's `DefEnv`. -/
theorem sh_xorN_value (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      (∀ f, SExpr.evalF shDefs f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Xe = (x : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Ye = (y : ℂ)) →
      SExpr.evalF shDefs (F + (k+1)) c (SExpr.app "xorN" [Ke, Xe, Ye])
        = ((xorNN k x y : Nat) : ℂ) :=
  xorN_value_gen shDefs xorN_lookup sh_bit_lookup x y




theorem sh_xorN_value_is_satisfiable (c : Ctx) :
    SExpr.evalF shDefs 3 c (SExpr.app "xorN" [SExpr.lit 2, SExpr.lit 1, SExpr.lit 3])
      = ((2 : Nat) : ℂ) := by
  have h := sh_xorN_value 1 3 2 0 c (SExpr.lit 2) (SExpr.lit 1) (SExpr.lit 3)
    (fun _ => valN_lit _ _ _ _) (fun _ => valN_lit _ _ _ _) (fun _ => valN_lit _ _ _ _)
  have e : xorNN 2 1 3 = 2 := by decide
  rw [e] at h
  exact h


/-! ## §N.5 `maj3`, `carryAt`, AND THE CARRY BRIDGE

⚠ THE FUEL RECURRENCES DIFFER PER DEFINE, and each must be read off its own body:
`bit` → `F+1`; `maj3` → `F+1`; `xorN` → `F + (k+1)` (recursion at the SAME depth as its `bit`s);
`carryAt` → `F + (2*k+1)` (recursion INSIDE a `maj3` call, so TWO per level, like `vCas`).
Guessing costs a build; guessing LOW makes the claim false past the fuel.

★★★ **THE CARRY BRIDGE.**  `carryAtN_eq_cuccaro_carry` is the last piece that made `majChain`'s
`ensures` reachable out of existing work: the corpus's arithmetic `carryAt` IS
`FormalRV/Arithmetic/`'s `cuccaro_carry` on `cuccaro_input_F`.  Its two halves were both already
there — `maj3(u,v,w) = w ⊕ ((u⊕w)*(v⊕w))` is `Boolean.majority` on bits (`maj3N_eq_majority`, eight
cases), and the register read-backs are `cuccaro_input_F_at_c_in` / `_at_b` / `_at_a`.

⚠ The base case is NOT `rfl`: `cuccaro_input_F` opens with `if q < q_start`, and `B < B` does not
reduce at a symbolic `B`.  `cuccaro_input_F_at_c_in` is what closes it. -/

/-! ## `maj3` -/

def maj3N (u v w : Nat) : Nat := Nat.xor w ((Nat.xor u w) * (Nat.xor v w))

theorem maj3_lookup : shDefs.find? (fun p => p.1 == "maj3")
    = some ("maj3", { params := ["u","v","w"],
                      body := SExpr.xor (.var "w")
                                (SExpr.mul (SExpr.xor (.var "u") (.var "w"))
                                           (SExpr.xor (.var "v") (.var "w"))) }) := rfl

theorem sh_maj3_unfold (F : Nat) (c : Ctx) (U V W : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "maj3" [U, V, W])
      = SExpr.evalF shDefs F
          { c with vars := [("u", SExpr.evalF shDefs F c U),
                            ("v", SExpr.evalF shDefs F c V),
                            ("w", SExpr.evalF shDefs F c W)] ++ c.vars }
          (SExpr.xor (.var "w")
            (SExpr.mul (SExpr.xor (.var "u") (.var "w")) (SExpr.xor (.var "v") (.var "w")))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [maj3_lookup]
  rfl

theorem sh_maj3_value (F : Nat) (c : Ctx) (U V W : SExpr) (u v w : Nat)
    (hu : SExpr.evalF shDefs F c U = (u : ℂ))
    (hv : SExpr.evalF shDefs F c V = (v : ℂ))
    (hw : SExpr.evalF shDefs F c W = (w : ℂ)) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "maj3" [U, V, W]) = ((maj3N u v w : Nat) : ℂ) := by
  rw [sh_maj3_unfold, hu, hv, hw]
  set c' : Ctx := { c with vars := [("u", (u:ℂ)), ("v", (v:ℂ)), ("w", (w:ℂ))] ++ c.vars } with hc'
  have hvu : SExpr.evalF shDefs F c' (SExpr.var "u") = (u : ℂ) := valN_var _ _ _ _ _ rfl
  have hvv : SExpr.evalF shDefs F c' (SExpr.var "v") = (v : ℂ) := valN_var _ _ _ _ _ rfl
  have hvw : SExpr.evalF shDefs F c' (SExpr.var "w") = (w : ℂ) := valN_var _ _ _ _ _ rfl
  exact valN_xor _ _ _ _ _ _ _ hvw
    (valN_mul _ _ _ _ _ _ _ (valN_xor _ _ _ _ _ _ _ hvu hvw) (valN_xor _ _ _ _ _ _ _ hvv hvw))

/-- ★ the corpus's ARITHMETIC majority IS `Boolean.majority` on bits. -/
theorem maj3N_eq_majority (a b cc : Bool) :
    maj3N (if a then 1 else 0) (if b then 1 else 0) (if cc then 1 else 0)
      = if Boolean.majority a b cc then 1 else 0 := by
  unfold maj3N Boolean.majority
  cases a <;> cases b <;> cases cc <;> rfl

/-! ## `carryAt` -/

def carryAtN : Nat → Nat → Nat → Nat → Nat
  | 0,     _, _, cin => cin
  | k + 1, u, v, cin => maj3N (carryAtN k u v cin) (bitN v k) (bitN u k)

abbrev carryAtBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.var "cin")
    (SExpr.app "maj3"
      [SExpr.app "carryAt" [SExpr.sub (.var "k") (.lit 1), .var "u", .var "v", .var "cin"],
       SExpr.app "bit" [.var "v", SExpr.sub (.var "k") (.lit 1)],
       SExpr.app "bit" [.var "u", SExpr.sub (.var "k") (.lit 1)]])

theorem carryAt_lookup : shDefs.find? (fun p => p.1 == "carryAt")
    = some ("carryAt", { params := ["k","u","v","cin"], body := carryAtBody }) := rfl

theorem sh_carryAt_unfold (F : Nat) (c : Ctx) (K U V C : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "carryAt" [K, U, V, C])
      = SExpr.evalF shDefs F
          { c with vars := [("k", SExpr.evalF shDefs F c K),
                            ("u", SExpr.evalF shDefs F c U),
                            ("v", SExpr.evalF shDefs F c V),
                            ("cin", SExpr.evalF shDefs F c C)] ++ c.vars }
          carryAtBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [carryAt_lookup]
  rfl

/-- ★★★★★ `carryAt` AS A VALUE.  Fuel `F + (2*k+1)`: the recursive call sits INSIDE a `maj3`
    call, so each level costs TWO (unlike `xorN`, whose recursion is at the same depth as its
    `bit`s). -/
theorem sh_carryAt_value (u v cin : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Ue Ve Ce : SExpr),
      (∀ f, SExpr.evalF shDefs f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Ue = (u : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Ve = (v : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Ce = (cin : ℂ)) →
      SExpr.evalF shDefs (F + (2*k+1)) c (SExpr.app "carryAt" [Ke, Ue, Ve, Ce])
        = ((carryAtN k u v cin : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Ue Ve Ce hK _ _ hC
      have hf : F + (2*0+1) = F + 1 := by omega
      rw [hf, sh_carryAt_unfold F c Ke Ue Ve Ce, hK F, hC F]
      set c' : Ctx := { c with vars := [("k", ((0:Nat):ℂ)),
                                        ("u", SExpr.evalF shDefs F c Ue),
                                        ("v", SExpr.evalF shDefs F c Ve),
                                        ("cin", (cin:ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq shDefs F c' _ _ _ _ 0 0 (carryAtN 0 u v cin)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact valN_var _ _ _ _ _ rfl
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke Ue Ve Ce hK hU hV hC
      have hf : F + (2*(K+1)+1) = (F + (2*K+2)) + 1 := by omega
      rw [hf, sh_carryAt_unfold (F + (2*K+2)) c Ke Ue Ve Ce,
          hK (F+(2*K+2)), hU (F+(2*K+2)), hV (F+(2*K+2)), hC (F+(2*K+2))]
      set c' : Ctx := { c with vars := [("k", ((K+1:Nat):ℂ)), ("u", (u:ℂ)), ("v", (v:ℂ)),
                                        ("cin", (cin:ℂ))] ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "k") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvu : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "u") = ((u:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvv : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "v") = ((v:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvc : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "cin") = ((cin:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF shDefs f c' (SExpr.sub (.var "k") (.lit 1)) = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub shDefs f c' (.var "k") (.lit 1) (K+1) 1 (hvk f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF shDefs (F + (2*K+1)) c'
          (SExpr.app "carryAt" [SExpr.sub (.var "k") (.lit 1), .var "u", .var "v", .var "cin"])
          = ((carryAtN K u v cin : Nat) : ℂ) := ih F c' _ _ _ _ hpred hvu hvv hvc
      have hbv : SExpr.evalF shDefs (F + (2*K+1)) c'
          (SExpr.app "bit" [.var "v", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN v K : Nat) : ℂ) := by
        have e : F + (2*K+1) = (F+2*K) + 1 := by omega
        rw [e]; exact sh_bit_value (F+2*K) c' _ _ v K (hvv _) (hpred _)
      have hbu : SExpr.evalF shDefs (F + (2*K+1)) c'
          (SExpr.app "bit" [.var "u", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN u K : Nat) : ℂ) := by
        have e : F + (2*K+1) = (F+2*K) + 1 := by omega
        rw [e]; exact sh_bit_value (F+2*K) c' _ _ u K (hvu _) (hpred _)
      refine valN_iteCmp_eq shDefs (F + (2*K+2)) c' _ _ _ _ (K+1) 0 (carryAtN (K+1) u v cin)
        (hvk _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        have e : F + (2*K+2) = (F + (2*K+1)) + 1 := by omega
        rw [e]
        exact sh_maj3_value (F + (2*K+1)) c' _ _ _ _ _ _ hrec hbv hbu

/-! ## ★★★★★★ THE CARRY BRIDGE — the corpus's `carryAt` IS Cuccaro's `cuccaro_carry` -/

theorem carryAtN_eq_cuccaro_carry (B u v : Nat) :
    ∀ k, carryAtN k u v 0
      = if cuccaro_carry (cuccaro_input_F B false u v) B k then 1 else 0 := by
  intro k
  induction k with
  | zero =>
      show (0:Nat) = if cuccaro_carry (cuccaro_input_F B false u v) B 0 then 1 else 0
      have h0 : cuccaro_carry (cuccaro_input_F B false u v) B 0 = false := by
        show cuccaro_input_F B false u v B = false
        exact cuccaro_input_F_at_c_in B false u v
      rw [h0]
      rfl
  | succ m ih =>
      show maj3N (carryAtN m u v 0) (bitN v m) (bitN u m) = _
      rw [ih]
      have hb : bitN v m = if cuccaro_input_F B false u v (B + 2*m + 1) then 1 else 0 := by
        rw [cuccaro_input_F_at_b]; rfl
      have ha : bitN u m = if cuccaro_input_F B false u v (B + 2*m + 2) then 1 else 0 := by
        rw [cuccaro_input_F_at_a]; rfl
      rw [hb, ha, maj3N_eq_majority]
      rfl


/-! ## §N.6 `majWord` — the Σ-define, and the last piece `majChain` was waiting on

★ `testBit_majWordN` says bit `j` of `majWord n u v 0` is `c_j ⊕ a_j` — which is EXACTLY what
`cuccaro_maj_chain_at_carry_a` says the even wires hold after the chain.  With
`carryAtN_eq_cuccaro_carry` (§N.5) and `testBit_xorNN` (§N.4), all three of `majChain`'s `ensures`
cell families now have both sides in the same form. -/

/-! ## `majWord` -/

def majWordN : Nat → Nat → Nat → Nat → Nat
  | 0,     _, _, _   => 0
  | n + 1, u, v, cin => majWordN n u v cin + (Nat.xor (carryAtN n u v cin) (bitN u n)) * 2^n

theorem majWordN_foldl (u v cin : Nat) :
    ∀ n, (List.range n).foldl
            (fun acc i => acc + (Nat.xor (carryAtN i u v cin) (bitN u i)) * 2^i) 0
          = majWordN n u v cin := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.foldl_append, ih]; rfl

abbrev majWordBody : SExpr :=
  SExpr.sum "i" (.var "n")
    (SExpr.mul
      (SExpr.xor (SExpr.app "carryAt" [.var "i", .var "u", .var "v", .var "cin"])
                 (SExpr.app "bit" [.var "u", .var "i"]))
      (SExpr.pow (.lit 2) (.var "i")))

theorem majWord_lookup : shDefs.find? (fun p => p.1 == "majWord")
    = some ("majWord", { params := ["n","u","v","cin"], body := majWordBody }) := rfl

theorem sh_majWord_unfold (F : Nat) (c : Ctx) (Ne Ue Ve Ce : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "majWord" [Ne, Ue, Ve, Ce])
      = SExpr.evalF shDefs F
          { c with vars := [("n", SExpr.evalF shDefs F c Ne),
                            ("u", SExpr.evalF shDefs F c Ue),
                            ("v", SExpr.evalF shDefs F c Ve),
                            ("cin", SExpr.evalF shDefs F c Ce)] ++ c.vars }
          majWordBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [majWord_lookup]
  rfl

/-- ★★★★★ `majWord` AS A VALUE.  Fuel `F + (2*n+1)`: the Σ body calls `carryAt i` for `i < n`, and
    the WORST of those needs `2*(n-1)+1 = 2*n-1`, so the body's `F + 2*n` covers every trip.
    ⚠ This is exactly why §8b's `hbo` had to be BOUNDED — at `k ≥ n` the fuel does not suffice and
    the equation is false. -/
theorem sh_majWord_value (u v cin : Nat) (n F : Nat) (c : Ctx) (Ne Ue Ve Ce : SExpr)
    (hN : ∀ f, SExpr.evalF shDefs f c Ne = (n : ℂ))
    (hU : ∀ f, SExpr.evalF shDefs f c Ue = (u : ℂ))
    (hV : ∀ f, SExpr.evalF shDefs f c Ve = (v : ℂ))
    (hC : ∀ f, SExpr.evalF shDefs f c Ce = (cin : ℂ)) :
    SExpr.evalF shDefs (F + (2*n+1)) c (SExpr.app "majWord" [Ne, Ue, Ve, Ce])
      = ((majWordN n u v cin : Nat) : ℂ) := by
  have hf : F + (2*n+1) = (F + 2*n) + 1 := by omega
  rw [hf, sh_majWord_unfold (F + 2*n) c Ne Ue Ve Ce,
      hN (F+2*n), hU (F+2*n), hV (F+2*n), hC (F+2*n)]
  set c' : Ctx := { c with vars := [("n", (n:ℂ)), ("u", (u:ℂ)), ("v", (v:ℂ)),
                                    ("cin", (cin:ℂ))] ++ c.vars } with hc'
  have hvn : SExpr.evalF shDefs (F+2*n) c' (SExpr.var "n") = (n : ℂ) := valN_var _ _ _ _ _ rfl
  rw [valN_sum shDefs (F+2*n) c' "i" _ _ n
        (fun i => (Nat.xor (carryAtN i u v cin) (bitN u i)) * 2^i) hvn ?_,
      majWordN_foldl u v cin n]
  intro k hk
  set d : Ctx := c'.withVar "i" ((k:Nat):ℂ) with hd
  have hvi : ∀ f, SExpr.evalF shDefs f d (SExpr.var "i") = ((k:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hd]; rfl)
  have hvu : ∀ f, SExpr.evalF shDefs f d (SExpr.var "u") = ((u:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hd]; simp [Ctx.withVar, Ctx.lookupVar, hc'])
  have hvv : ∀ f, SExpr.evalF shDefs f d (SExpr.var "v") = ((v:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hd]; simp [Ctx.withVar, Ctx.lookupVar, hc'])
  have hvc : ∀ f, SExpr.evalF shDefs f d (SExpr.var "cin") = ((cin:Nat):ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hd]; simp [Ctx.withVar, Ctx.lookupVar, hc'])
  have hca : SExpr.evalF shDefs (F+2*n) d
      (SExpr.app "carryAt" [.var "i", .var "u", .var "v", .var "cin"])
      = ((carryAtN k u v cin : Nat) : ℂ) := by
    have e : F + 2*n = (F + (2*n - 2*k - 1)) + (2*k+1) := by omega
    rw [e]
    exact sh_carryAt_value u v cin k (F + (2*n - 2*k - 1)) d _ _ _ _ hvi hvu hvv hvc
  have hbu : SExpr.evalF shDefs (F+2*n) d (SExpr.app "bit" [.var "u", .var "i"])
      = ((bitN u k : Nat) : ℂ) := by
    have e : F + 2*n = (F + 2*n - 1) + 1 := by omega
    rw [e]
    exact sh_bit_value (F + 2*n - 1) d _ _ u k (hvu _) (hvi _)
  exact valN_mul _ _ _ _ _ _ _ (valN_xor _ _ _ _ _ _ _ hca hbu)
    (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (hvi _))

/-! ## the BIT form -/

/-- one cell of `majWord`, as a 0/1 literal of a Bool. -/
theorem majWord_cell_eq (B u v m : Nat) :
    Nat.xor (carryAtN m u v 0) (bitN u m)
      = if (cuccaro_carry (cuccaro_input_F B false u v) B m ^^ Nat.testBit u m) then 1 else 0 := by
  rw [carryAtN_eq_cuccaro_carry B u v m]
  unfold bitN
  cases cuccaro_carry (cuccaro_input_F B false u v) B m <;> cases Nat.testBit u m <;> rfl

theorem majWordN_lt (n u v : Nat) : majWordN n u v 0 < 2^n := by
  induction n with
  | zero => simp [majWordN]
  | succ m ih =>
      have hb : Nat.xor (carryAtN m u v 0) (bitN u m) ≤ 1 := by
        rw [majWord_cell_eq 0 u v m]
        cases (cuccaro_carry (cuccaro_input_F 0 false u v) 0 m ^^ Nat.testBit u m) <;> simp
      have hp : (2:Nat)^(m+1) = 2^m + 2^m := by rw [pow_succ]; ring
      show majWordN m u v 0 + (Nat.xor (carryAtN m u v 0) (bitN u m)) * 2^m < 2^(m+1)
      have := Nat.mul_le_mul_right (2^m) hb
      omega

/-- ★★★★★ **`majWord n u v 0` IS THE CARRY-XOR-`a` WORD** — bit `j` is
    `c_j ⊕ a_j`, which is exactly what `cuccaro_maj_chain_at_carry_a` says the even wires hold. -/
theorem testBit_majWordN (B u v : Nat) :
    ∀ (n j : Nat), j < n →
      Nat.testBit (majWordN n u v 0) j
        = (cuccaro_carry (cuccaro_input_F B false u v) B j ^^ Nat.testBit u j) := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ m ih =>
      intro j hj
      have hlt : majWordN m u v 0 < 2^m := majWordN_lt m u v
      show Nat.testBit (majWordN m u v 0 + (Nat.xor (carryAtN m u v 0) (bitN u m)) * 2^m) j = _
      rw [majWord_cell_eq B u v m]
      by_cases hb : (cuccaro_carry (cuccaro_input_F B false u v) B m ^^ Nat.testBit u m) = true
      · rw [if_pos hb, Nat.one_mul, Nat.add_comm]
        by_cases hjm : j = m
        · subst hjm
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hb]
          rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega : j < m), ih j (by omega)]
      · rw [Bool.not_eq_true] at hb
        rw [if_neg (by simp [hb]), Nat.zero_mul, Nat.add_zero]
        by_cases hjm : j = m
        · subst hjm
          rw [Nat.testBit_lt_two_pow hlt, hb]
        · exact ih j (by omega)


/-! ## §N.7 ★★★★★★ **THE `majChain` ROW** — every part off the shelf

    ✅ CIRCUIT    majChain_lower                       the parse IS `cuccaro_maj_chain`
    ✅ SEMANTICS  c_eval_gateCom (§12)
    ✅ ASSUMES    adder_basisOf                        its writer IS `adder`'s, VERBATIM
    ✅ EVEN band  testBit_majWordN  ↔ cuccaro_maj_chain_at_carry_a
    ✅ ODD  band  testBit_xorNN     ↔ cuccaro_maj_chain_at_b_xor
    ✅ TOP  wire  carryAtN_eq_cuccaro_carry ↔ cuccaro_maj_chain_at_top_carry

★ `majChain_assumes : shMajChainReq.assumes = shAdderReq.assumes := rfl` — the two blocks share a
writer, so the `adder` row's hardest lemma is reused with no restatement.

⚠ The `b`-band matches only up to `Bool.xor_comm`: the corpus writes `xorN(n, u, v)` (so
`u_j ⊕ v_j`) and `cuccaro_maj_chain_at_b_xor` gives `b_j ⊕ a_j` = `v_j ⊕ u_j`.  Same value, opposite
argument order — worth checking rather than assuming, since a genuine swap would be a real defect.

⚠ Do NOT `set` the post-state: folding `Gate.applyNat (cuccaro_maj_chain N B) f0` into a local
blocks the `cuccaro_maj_chain_at_*` rewrites, which are stated on the unfolded application. -/

/-- the even band `q[base, base+2n : 2)` — the CARRY wires. -/
theorem wires_carryband (de : DefEnv) (F : Nat) (c : Ctx) (B N : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.var "base")
          (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n"))) (SExpr.lit 2))
      = strideWires B 2 N := by
  rw [wires_strided_q de F c _ _ _ B (B+2*N) 2 hb
        (valN_add _ _ _ _ _ B (2*N) hb (valN_mul _ _ _ _ _ 2 N (valN_lit _ _ _ _) hn))
        (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_top (de : DefEnv) (F : Nat) (c : Ctx) (B N : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.one Space.q (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "n"))))
      = [B + 2*N] := by
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires,
    valN_toN (valN_add _ _ _ _ _ B (2*N) hb (valN_mul _ _ _ _ _ 2 N (valN_lit _ _ _ _) hn)),
    hsp, Bool.false_eq_true, if_false]
  simp

theorem testBit_zero_of_bool (b : Bool) : Nat.testBit (if b then 1 else 0) 0 = b := by
  cases b <;> rfl

/-! ## the pins -/

theorem majChain_binders : shMajChainReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "n"))), ("v", some (SExpr.pow (.lit 2) (.var "n")))] :=
  rfl

theorem majChain_assumes : shMajChainReq.assumes = shAdderReq.assumes := rfl

theorem majChain_ensures : shMajChainReq.ensures
    = some { ket := .w (Writer.tensor
        (Writer.tensor
          (Writer.ketE (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])
            (Band.strided Space.q (.var "base")
              (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2)))
          (Writer.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"])
            (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
              (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
        (Writer.ketE (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])
          (Band.one Space.q (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n")))))) } := rfl

/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem majChain_correct (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple shMajChainReq shDefs (F + (2*N+1)) c dim
      (gateCom dim (cuccaro_maj_chain N B)) := by
  have hwt : Gate.WellTyped dim (cuccaro_maj_chain N B) :=
    gate_wellTyped_mono
      ((cuccaro_adder_correct_full N B 0 0 (Nat.two_pow_pos N) (Nat.two_pow_pos N)).1).1 (by omega)
  refine specTriple_of_basis_relabel shMajChainReq shDefs (F + (2*N+1)) c dim _ _ _
    (fun c' => Gate.applyNat (cuccaro_maj_chain N B)
        (basisOf shDefs (F + (2*N+1)) c'
          (Writer.tensor
            (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
              (Writer.ketE (.var "v")
                (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
            (Writer.ketE (.var "u")
              (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
                (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
                (.lit 2)))) (fun _ => false)))
    majChain_assumes majChain_ensures rfl rfl ?_
  rw [majChain_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hb : SExpr.evalF shDefs (F + (2*N+1)) cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : SExpr.evalF shDefs (F + (2*N+1)) cc (SExpr.var "n") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hbA : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "base") = (B : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hnA : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "n") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hpow : ∀ (d : Ctx), SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.var "n") = (N : ℂ) →
      toN (SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.pow (.lit 2) (.var "n"))) = 2^N :=
    fun d hd => valN_toN (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) hd)
  have hjuN : ju < 2^N := by
    rw [hpow c (valN_var _ _ _ _ _ hnc)] at hju; exact hju
  have hjvN : jv < 2^N := by
    rw [hpow (c.withVar "u" ((ju : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc))] at hjv
    exact hjv
  have hin := adder_basisOf shDefs (F + (2*N+1)) cc B N ju jv hb hn (hu _) (hv _) hjuN hjvN
  set f0 := cuccaro_input_F B false ju jv with hf0
  -- the three ensures VALUES
  have hMW : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])) = majWordN N ju jv 0 :=
    valN_toN (sh_majWord_value ju jv 0 N F cc _ _ _ _ hnA (hu) (hv) (fun f => valN_lit _ _ _ _))
  have hXN : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "xorN" [.var "n", .var "u", .var "v"])) = xorNN N ju jv := by
    refine valN_toN ?_
    have e : F + (2*N+1) = (F + N) + (N+1) := by omega
    rw [e]
    exact sh_xorN_value ju jv N (F+N) cc _ _ _ hnA (hu) (hv)
  have hCA : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])) = carryAtN N ju jv 0 :=
    valN_toN (sh_carryAt_value ju jv 0 N F cc _ _ _ _ hnA (hu) (hv) (fun f => valN_lit _ _ _ _))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carryband shDefs (F + (2*N+1)) cc B N hb hn,
               wires_odd shDefs (F + (2*N+1)) cc B N hb hn,
               wires_top shDefs (F + (2*N+1)) cc B N hb hn,
               hMW, hXN, hCA, List.mem_append] at hp
    simp only [hin]
    rcases hp with (hp | hp) | hp
    · -- the CARRY band (even wires) — `majWord`
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem B 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, ← hf0]
      rw [testBit_majWordN B ju jv N q.2 hlt,
          cuccaro_maj_chain_at_carry_a N B f0 q.2 hlt, hf0, cuccaro_input_F_at_a]
    · -- the `b` band (odd wires) — `xorN`
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, ← hf0]
      rw [testBit_xorNN ju jv N q.2 hlt,
          show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega,
          cuccaro_maj_chain_at_b_xor N B f0 q.2 hlt, hf0,
          cuccaro_input_F_at_a, cuccaro_input_F_at_b]
      exact Bool.xor_comm _ _
    · -- the TOP wire — `carryAt`
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨by omega, ?_⟩
      simp only [← hf0]
      rw [carryAtN_eq_cuccaro_carry B ju jv N, testBit_zero_of_bool,
          cuccaro_maj_chain_at_top_carry N B f0]
  · exact c_eval_gateCom _ hwt _

/-- ★★★★★★ **THE TWO HALVES MEET** for `majChain`. -/
theorem majChain_meets_its_spec (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
            (Circ.call "majChain" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
              [] dim [("n", N), ("base", B)] 0 = some C) :
    specTriple shMajChainReq shDefs (F + (2*N+1)) c dim C := by
  rw [majChain_lower] at hC
  cases hC
  exact majChain_correct F c dim N B hnc hbc hdim


/-- ⚠⚠ ANTI-VACUITY: `B + 2*N + 1 ≤ dim` and `hC` discharged together at the smallest legal
    setting (`n = 1`, `base = 0`, `dim = 3`), `hC` from the corpus's own lowering. -/
theorem majChain_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ)) :
    specTriple shMajChainReq shDefs (F + (2*1+1)) c 3 (gateCom 3 (cuccaro_maj_chain 1 0)) :=
  majChain_meets_its_spec F c 3 1 0 hnc hbc (by omega) _ (majChain_lower 3 1 0)


/-! ## §N.8 ★★★★★★ **THE `umaChainRev` ROW** — three `rfl` pins do most of the work

★★ THE CORPUS LINES ITS OWN BLOCKS UP, and three `rfl`s say so:
    `shUmaChainRevReq.assumes = shMajChainReq.ensures`   — the unzip starts where the zip ended
    `shUmaChainRevReq.ensures = shAdderReq.ensures`      — and finishes where the adder does
    `shUmaChainRevReq.binders = shAdderReq.binders`
So the `ensures` half is `adder_correct`'s cell argument REUSED VERBATIM, and the only new work is
the `assumes`: `majChain_post_basisOf`.

★ AND THE COMPOSITE IS DEFINITIONAL: `cuccaro_n_bit_adder_full = seq maj uma` and
`Gate.applyNat (seq a b) f = applyNat b (applyNat a f)`, so
`applyNat uma (applyNat maj f0) = applyNat adder f0` by `rfl` — which is what lets
`cuccaro_adder_correct_full` discharge this row's `ensures` even though the row is only the SECOND
half of the adder.

⚠ `majChain_post_basisOf` needs the FRAME lemmas (`cuccaro_maj_chain_frame_below` / `_above`),
because the two sides must agree OFF the band too: below `base` and above `base + 2n` the corpus
writes `false` while the Cuccaro side is `f0` untouched — and `f0` is only `false` there because
`u, v < 2^n`.  The binder bounds are load-bearing again.

⚠ The three bands EXACTLY tile `[base, base+2n]`: even offsets `0..2n-2`, odd `1..2n-1`, and the
top wire `2n`.  If they did not, the `funext` would have an uncovered case and the lemma would be
false, not merely hard. -/

/-! ★ THE TWO PINS THAT MAKE THIS CHEAP -/

theorem umaChainRev_assumes : shUmaChainRevReq.assumes = shMajChainReq.ensures := rfl
theorem umaChainRev_ensures : shUmaChainRevReq.ensures = shAdderReq.ensures := rfl
theorem umaChainRev_binders : shUmaChainRevReq.binders = shAdderReq.binders := rfl

/-! ★ the MID state: `majChain`'s `ensures` assignment IS `applyNat cuccaro_maj_chain` -/

theorem majChain_post_basisOf (F : Nat) (cc : Ctx) (B N ju jv : Nat)
    (hb : SExpr.evalF shDefs F cc (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF shDefs F cc (SExpr.var "n") = (N : ℂ))
    (hMW : toN (SExpr.evalF shDefs F cc
      (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])) = majWordN N ju jv 0)
    (hXN : toN (SExpr.evalF shDefs F cc
      (SExpr.app "xorN" [.var "n", .var "u", .var "v"])) = xorNN N ju jv)
    (hCA : toN (SExpr.evalF shDefs F cc
      (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])) = carryAtN N ju jv 0)
    (hul : ju < 2^N) (hvl : jv < 2^N) :
    basisOf shDefs F cc
        (Writer.tensor
          (Writer.tensor
            (Writer.ketE (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])
              (Band.strided Space.q (.var "base")
                (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2)))
            (Writer.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"])
              (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
                (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
          (Writer.ketE (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])
            (Band.one Space.q (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))))))
        (fun _ => false)
      = Gate.applyNat (cuccaro_maj_chain N B) (cuccaro_input_F B false ju jv) := by
  funext w
  set f0 := cuccaro_input_F B false ju jv with hf0
  show writeBits (Band.wires shDefs F cc _) (toN (SExpr.evalF shDefs F cc _))
        (writeBits (Band.wires shDefs F cc _) (toN (SExpr.evalF shDefs F cc _))
          (writeBits (Band.wires shDefs F cc _) (toN (SExpr.evalF shDefs F cc _))
            (fun _ => false))) w = _
  rw [wires_carryband shDefs F cc B N hb hn, wires_odd shDefs F cc B N hb hn,
      wires_top shDefs F cc B N hb hn, hMW, hXN, hCA]
  show setAt (writeBits (strideWires (B+1) 2 N) (xorNN N ju jv)
              (writeBits (strideWires B 2 N) (majWordN N ju jv 0) (fun _ => false)))
        (B + 2*N) (Nat.testBit (carryAtN N ju jv 0) 0) w = _
  by_cases htop : w = B + 2*N
  · subst htop
    simp only [setAt, beq_self_eq_true, if_true]
    rw [carryAtN_eq_cuccaro_carry B ju jv N, testBit_zero_of_bool,
        cuccaro_maj_chain_at_top_carry N B f0]
  · have hb1 : ((w == (B + 2*N)) = false) := by simp [htop]
    simp only [setAt, hb1, Bool.false_eq_true, if_false]
    by_cases hlo : w < B
    · rw [writeBits_stride_off (B+1) 2 _ N _ w (fun i _ => by omega),
          writeBits_stride_off B 2 _ N _ w (fun i _ => by omega),
          cuccaro_maj_chain_frame_below N B f0 w hlo, hf0]
      unfold cuccaro_input_F
      rw [if_pos hlo]
    · by_cases hhi : B + 2*N + 1 ≤ w
      · rw [writeBits_stride_off (B+1) 2 _ N _ w (fun i _ => by omega),
            writeBits_stride_off B 2 _ N _ w (fun i _ => by omega),
            cuccaro_maj_chain_frame_above N B f0 w hhi, hf0]
        unfold cuccaro_input_F
        rw [if_neg hlo]
        simp only []
        by_cases hi0 : w - B = 0
        · omega
        · rw [if_neg hi0]
          by_cases hpar : (w - B) % 2 = 1
          · rw [if_pos hpar,
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hvl
                  (Nat.pow_le_pow_right (by omega) (by omega)))]
          · rw [if_neg hpar,
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hul
                  (Nat.pow_le_pow_right (by omega) (by omega)))]
      · -- inside the band, and not the top wire
        by_cases hpar : (w - B) % 2 = 1
        · -- the ODD band
          have hj : (w - B - 1)/2 < N := by omega
          have hw : w = (B+1) + 2 * ((w - B - 1)/2) := by omega
          rw [hw, writeBits_stride_at (B+1) 2 _ (by omega) N _ ((w - B - 1)/2) hj,
              testBit_xorNN ju jv N ((w - B - 1)/2) hj,
              show B + 1 + 2 * ((w-B-1)/2) = B + 2 * ((w-B-1)/2) + 1 by omega,
              cuccaro_maj_chain_at_b_xor N B f0 ((w - B - 1)/2) hj, hf0,
              cuccaro_input_F_at_a, cuccaro_input_F_at_b]
          exact Bool.xor_comm _ _
        · -- the EVEN band
          have hj : (w - B)/2 < N := by omega
          have hw : w = B + 2 * ((w - B)/2) := by omega
          rw [hw, writeBits_stride_off (B+1) 2 _ N _ (B + 2*((w-B)/2)) (fun i _ => by omega),
              writeBits_stride_at B 2 _ (by omega) N _ ((w - B)/2) hj,
              testBit_majWordN B ju jv N ((w - B)/2) hj,
              cuccaro_maj_chain_at_carry_a N B f0 ((w - B)/2) hj, hf0, cuccaro_input_F_at_a]


/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem umaChainRev_correct (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple shUmaChainRevReq shDefs (F + (2*N+1)) c dim
      (gateCom dim (cuccaro_uma_chain_reverse N B)) := by
  have hwt : Gate.WellTyped dim (cuccaro_uma_chain_reverse N B) :=
    gate_wellTyped_mono
      ((cuccaro_adder_correct_full N B 0 0 (Nat.two_pow_pos N) (Nat.two_pow_pos N)).1).2 (by omega)
  refine specTriple_of_basis_relabel shUmaChainRevReq shDefs (F + (2*N+1)) c dim _ _ _
    (fun c' => Gate.applyNat (cuccaro_uma_chain_reverse N B)
        (basisOf shDefs (F + (2*N+1)) c'
          (Writer.tensor
            (Writer.tensor
              (Writer.ketE (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])
                (Band.strided Space.q (.var "base")
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2)))
              (Writer.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"])
                (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
            (Writer.ketE (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])
              (Band.one Space.q (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))))))
          (fun _ => false)))
    umaChainRev_assumes umaChainRev_ensures rfl rfl ?_
  rw [umaChainRev_binders, adder_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hb : SExpr.evalF shDefs (F + (2*N+1)) cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hnA : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "n") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hpow : ∀ (d : Ctx), SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.var "n") = (N : ℂ) ->
      toN (SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.pow (.lit 2) (.var "n"))) = 2^N :=
    fun d hd => valN_toN (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) hd)
  have hjuN : ju < 2^N := by rw [hpow c (valN_var _ _ _ _ _ hnc)] at hju; exact hju
  have hjvN : jv < 2^N := by
    rw [hpow (c.withVar "u" ((ju : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc))] at hjv
    exact hjv
  have hMW : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])) = majWordN N ju jv 0 :=
    valN_toN (sh_majWord_value ju jv 0 N F cc _ _ _ _ hnA hu hv (fun f => valN_lit _ _ _ _))
  have hXN : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "xorN" [.var "n", .var "u", .var "v"])) = xorNN N ju jv := by
    refine valN_toN ?_
    have e : F + (2*N+1) = (F + N) + (N+1) := by omega
    rw [e]
    exact sh_xorN_value ju jv N (F+N) cc _ _ _ hnA hu hv
  have hCA : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])) = carryAtN N ju jv 0 :=
    valN_toN (sh_carryAt_value ju jv 0 N F cc _ _ _ _ hnA hu hv (fun f => valN_lit _ _ _ _))
  have hmid := majChain_post_basisOf (F + (2*N+1)) cc B N ju jv hb (hnA _) hMW hXN hCA hjuN hjvN
  have hfull := cuccaro_adder_correct_full N B ju jv hjuN hjvN
  set f0 := cuccaro_input_F B false ju jv with hf0
  -- the composite IS the full adder, definitionally
  have hcomp : Gate.applyNat (cuccaro_uma_chain_reverse N B)
      (Gate.applyNat (cuccaro_maj_chain N B) f0)
      = Gate.applyNat (cuccaro_n_bit_adder_full N B) f0 := rfl
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carry shDefs (F + (2*N+1)) cc B hb,
               wires_odd shDefs (F + (2*N+1)) cc B N hb (hnA _),
               wires_even shDefs (F + (2*N+1)) cc B N hb (hnA _), List.mem_append] at hp
    have hV : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
        (SExpr.mod (SExpr.add (.var "u") (.var "v")) (SExpr.pow (.lit 2) (.var "n"))))
        = (ju + jv) % 2^N :=
      valN_toN (valN_mod _ _ _ _ _ (ju+jv) (2^N)
        (valN_add _ _ _ _ _ ju jv (hu _) (hv _))
        (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) (hnA _)) (Nat.two_pow_pos N))
    simp only [hmid, hcomp]
    rcases hp with (hp | hp) | hp
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, hfull.2.2.2⟩
    · simp only [hV, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe]
      have hh := cuccaro_target_val_testBit N B
        (Gate.applyNat (cuccaro_n_bit_adder_full N B) f0) q.2 hlt
      rw [hfull.2.1] at hh
      rw [show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega, ← hh]
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, valN_toN (hu _)]
      have hh := cuccaro_read_val_testBit N B
        (Gate.applyNat (cuccaro_n_bit_adder_full N B) f0) q.2 hlt
      rw [hfull.2.2.1] at hh
      rw [show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega, ← hh]
  · exact c_eval_gateCom _ hwt _

theorem umaChainRev_meets_its_spec (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
            (Circ.call "umaChainRev" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
              [] dim [("n", N), ("base", B)] 0 = some C) :
    specTriple shUmaChainRevReq shDefs (F + (2*N+1)) c dim C := by
  rw [umaChainRev_lower] at hC
  cases hC
  exact umaChainRev_correct F c dim N B hnc hbc hdim


/-- ⚠⚠ ANTI-VACUITY at the smallest legal setting, `hC` from the corpus's own lowering. -/
theorem umaChainRev_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ)) :
    specTriple shUmaChainRevReq shDefs (F + (2*1+1)) c 3
      (gateCom 3 (cuccaro_uma_chain_reverse 1 0)) :=
  umaChainRev_meets_its_spec F c 3 1 0 hnc hbc (by omega) _ (umaChainRev_lower 3 1 0)


/-! ## §N.9 ★★★★★★ **THE `majChainInv` ROW** — the channel is the IDENTITY, and that is a theorem

★★ Three more `rfl` pins:
    `shMajChainInvReq.assumes = shMajChainReq.ensures`   — it starts where `majChain` ended
    `shMajChainInvReq.ensures = shAdderReq.assumes`      — and lands back on the INPUT encoding
    `shMajChainInvReq.binders = shAdderReq.binders`
So this block says "the inverse chain undoes the chain", and
`cuccaro_maj_chain_inv_after_chain_eq_id` says exactly that, already proved.  The `ensures` cells
are then just `cuccaro_input_F_at_c_in` / `_at_b` / `_at_a` — the register read-backs.

★ THE SHAPE IS `umaChainRev`'s, REUSED: `cuccaro_maj_chain_inv (n+1) q = seq (inv n (q+2)) (MAJ_inv q …)`
peels the same end as `cuccaro_uma_chain_reverse`, so §12b's `downGate` / `toBaseCom_downFrom_gate`
/ `downGate_succ_outer` apply unchanged.  `MAJinv`'s `.prog` body is `cuccaro_MAJ_inv` verbatim.

⚠ `cuccaro_maj_chain_inv` lives in `CuccaroSQIRStyle.lean`, NOT `CuccaroFull.lean` — the forward
chain and its inverse are in different files, which is why the first search for it came up empty. -/

/-! ★ THE PINS — the corpus lines these up too -/

theorem majChainInv_assumes : shMajChainInvReq.assumes = shMajChainReq.ensures := rfl
theorem majChainInv_ensures : shMajChainInvReq.ensures = shAdderReq.assumes := rfl
theorem majChainInv_binders : shMajChainInvReq.binders = shAdderReq.binders := rfl

/-! ★ the SHAPE — `unrollDown` again, and `cuccaro_maj_chain_inv` peels the same way -/

theorem cuccaro_maj_chain_inv_eq_downGate :
    ∀ (n q : Nat),
      cuccaro_maj_chain_inv n q
        = downGate (fun k => cuccaro_MAJ_inv (q + 2*k) (q + 2*k + 1) (q + 2*k + 2)) Gate.I n := by
  intro n
  induction n with
  | zero => intro q; rfl
  | succ m ih =>
      intro q
      have hfun : (fun k => cuccaro_MAJ_inv (q + 2*(k+1)) (q + 2*(k+1) + 1) (q + 2*(k+1) + 2))
                = (fun k => cuccaro_MAJ_inv ((q+2) + 2*k) ((q+2) + 2*k + 1) ((q+2) + 2*k + 2)) := by
        funext k
        have e : q + 2*(k+1) = (q+2) + 2*k := by omega
        rw [e]
      rw [downGate_succ_outer, hfun, ← ih (q+2)]
      show Gate.seq (cuccaro_maj_chain_inv m (q+2)) (cuccaro_MAJ_inv q (q+1) (q+2))
          = Gate.seq (cuccaro_maj_chain_inv m (q+2))
              (cuccaro_MAJ_inv (q + 2*0) (q + 2*0 + 1) (q + 2*0 + 2))
      norm_num

theorem majinvCell_lower_G (dim a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env
        (Circ.call "MAJinv" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_MAJ_inv a (a+1) (a+2))) := by
  have h : (FormalRV.QParam.elabAt shGadgets [] (F+4) env
      (Circ.call "MAJinv" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CCX (0+a) (0+(a+1)) (0+(a+2))))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+a)))
                 (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+(a+1)))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

theorem majChainInv_unroll_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env)
          (Circ.call "MAJinv" (litTriple (B + 2*k)) MapExpr.idM)) N).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain_inv N B)) := by
  show (FormalRV.QParam.downFrom _ Circ.skip N).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_downFrom_gate [] venv 0 _
        (fun k => cuccaro_MAJ_inv (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => majinvCell_lower_G dim (B + 2*k) F _ venv) N Circ.skip Gate.I rfl,
      cuccaro_maj_chain_inv_eq_downGate N B]

theorem majChainInv_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "majChainInv" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain_inv N B)) :=
  majChainInv_unroll_lower_G dim N B (F+2) env venv

theorem majinvCell_lower (dim N B k F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) [("k", k), ("n", N), ("base", B)]
        (Circ.call "MAJinv" cellArgs MapExpr.idM)).toBaseCom [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_MAJ_inv (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))) :=
  majinvCell_lower_G dim (B + 2*k) F _ _

theorem majChainInv_lower_F (dim N B F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) [("n", N), ("base", B)]
        (Circ.call "majChainInv" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_maj_chain_inv N B)) :=
  majChainInv_lower_G dim N B F _ _

theorem majChainInv_lower (dim N B : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
        (Circ.call "majChainInv" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_maj_chain_inv N B)) := majChainInv_lower_F dim N B 0

/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem majChainInv_correct (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple shMajChainInvReq shDefs (F + (2*N+1)) c dim
      (gateCom dim (cuccaro_maj_chain_inv N B)) := by
  have hwt : Gate.WellTyped dim (cuccaro_maj_chain_inv N B) :=
    cuccaro_maj_chain_inv_wellTyped N B dim (by omega)
  refine specTriple_of_basis_relabel shMajChainInvReq shDefs (F + (2*N+1)) c dim _ _ _
    (fun c' => Gate.applyNat (cuccaro_maj_chain_inv N B)
        (basisOf shDefs (F + (2*N+1)) c'
          (Writer.tensor
            (Writer.tensor
              (Writer.ketE (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])
                (Band.strided Space.q (.var "base")
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2)))
              (Writer.ketE (SExpr.app "xorN" [.var "n", .var "u", .var "v"])
                (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
            (Writer.ketE (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])
              (Band.one Space.q (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))))))
          (fun _ => false)))
    majChainInv_assumes majChainInv_ensures rfl rfl ?_
  rw [majChainInv_binders, adder_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hb : SExpr.evalF shDefs (F + (2*N+1)) cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hnA : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "n") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hpow : ∀ (d : Ctx), SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.var "n") = (N : ℂ) →
      toN (SExpr.evalF shDefs (F + (2*N+1)) d (SExpr.pow (.lit 2) (.var "n"))) = 2^N :=
    fun d hd => valN_toN (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) hd)
  have hjuN : ju < 2^N := by rw [hpow c (valN_var _ _ _ _ _ hnc)] at hju; exact hju
  have hjvN : jv < 2^N := by
    rw [hpow (c.withVar "u" ((ju : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc))] at hjv
    exact hjv
  have hMW : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "majWord" [.var "n", .var "u", .var "v", .lit 0])) = majWordN N ju jv 0 :=
    valN_toN (sh_majWord_value ju jv 0 N F cc _ _ _ _ hnA hu hv (fun f => valN_lit _ _ _ _))
  have hXN : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "xorN" [.var "n", .var "u", .var "v"])) = xorNN N ju jv := by
    refine valN_toN ?_
    have e : F + (2*N+1) = (F + N) + (N+1) := by omega
    rw [e]
    exact sh_xorN_value ju jv N (F+N) cc _ _ _ hnA hu hv
  have hCA : toN (SExpr.evalF shDefs (F + (2*N+1)) cc
      (SExpr.app "carryAt" [.var "n", .var "u", .var "v", .lit 0])) = carryAtN N ju jv 0 :=
    valN_toN (sh_carryAt_value ju jv 0 N F cc _ _ _ _ hnA hu hv (fun f => valN_lit _ _ _ _))
  have hmid := majChain_post_basisOf (F + (2*N+1)) cc B N ju jv hb (hnA _) hMW hXN hCA hjuN hjvN
  -- ★ the inverse UNDOES the chain: the whole channel is the IDENTITY on the input encoding
  have hid : Gate.applyNat (cuccaro_maj_chain_inv N B)
      (Gate.applyNat (cuccaro_maj_chain N B) (cuccaro_input_F B false ju jv))
      = cuccaro_input_F B false ju jv :=
    cuccaro_maj_chain_inv_after_chain_eq_id N B _
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carry shDefs (F + (2*N+1)) cc B hb,
               wires_odd shDefs (F + (2*N+1)) cc B N hb (hnA _),
               wires_even shDefs (F + (2*N+1)) cc B N hb (hnA _),
               valN_toN (hu _), valN_toN (hv _), List.mem_append] at hp
    simp only [hmid, hid]
    rcases hp with (hp | hp) | hp
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, cuccaro_input_F_at_c_in B false ju jv⟩
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega]
      exact cuccaro_input_F_at_b B q.2 false ju jv
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega]
      exact cuccaro_input_F_at_a B q.2 false ju jv
  · exact c_eval_gateCom _ hwt _

theorem majChainInv_meets_its_spec (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
            (Circ.call "majChainInv" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
              [] dim [("n", N), ("base", B)] 0 = some C) :
    specTriple shMajChainInvReq shDefs (F + (2*N+1)) c dim C := by
  rw [majChainInv_lower] at hC
  cases hC
  exact majChainInv_correct F c dim N B hnc hbc hdim


/-- ⚠⚠ ANTI-VACUITY at the smallest legal setting, `hC` from the corpus's own lowering. -/
theorem majChainInv_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ)) :
    specTriple shMajChainInvReq shDefs (F + (2*1+1)) c 3
      (gateCom 3 (cuccaro_maj_chain_inv 1 0)) :=
  majChainInv_meets_its_spec F c 3 1 0 hnc hbc (by omega) _ (majChainInv_lower 3 1 0)


/-! ## §N.10 ★★★★★★ **THE `prepConst` ROW** — the FIRST CONSUMER OF §12c, THE TRANSPLANT DRIVER

```
gadget prepConst[q: base + 2*bits + 1](bits, base, cst):
  for 0 <= b < bits:
    if (cst >> b) % 2 = 1:
      X(base+2*b+2)
```

★ The predicate parses to a dedicated `GPred.testBit (var "cst") (var "b")`, and `GPred.eval`
makes it LITERALLY `Nat.testBit C k`.  At a symbolic `cst` it does not reduce — so unlike
`gidneyLast` / `gidneyForwardProp`, no `cases` on the index helps.  The cell is instead DEFINED with
the same `if`, and `hg` goes through by `by_cases` + `elab_ite`.  That is the general recipe for a
compile-time branch on a PARAMETER rather than on the loop index.

⚠ `(if p then a else b).toBaseCom` is NOT `rfl`-equal to `if p then a.toBaseCom else b.toBaseCom`
at a symbolic `p` — pushing a function through an `ite` needs the case split.  Do the `by_cases`
FIRST, then `elab_ite`.

★★★ **2026-08-23 — THIS ROW WAS RE-DERIVED THROUGH `specTriple_of_gate_transplant` (§12c), WHICH
UNTIL THAT DAY HAD ZERO CONSUMERS** (`PLAN_ARITHMETIC_PORT.md` §H0).  The measurement, because the
whole `FormalRV/Arithmetic/` port is costed against it:

| | hand-rolled | via §12c |
|---|---:|---:|
| row proof | 53 | 46 (40 of tactic + 6 of comment) |
| loop-semantics machinery it needs | 50 — `pcAct` 2, `pcCell_basis` 10, `pc_fold` 38 | **0** |
| **total, row-specific** | **103** | **46** |

⚠ HONEST CAVEAT: `pcFold_eq_gateCom` (23 lines) is counted at ZERO because it ALREADY EXISTED —
`compareConst` (§N.15) wrote it.  A row with no such bridge yet must write one, so the fair range
for a FRESH transplant is **46–69 against 103**: a 33–55% reduction, and the floor is what a family
pays once, not per row (one bridge serves every gadget over the same `Gate`).

⚠⚠ **AND THE 50 DELETED LINES ARE THE WHOLE POINT, NOT THE 7.**  The row proof barely moved; what
vanished is the LOOP INDUCTION.  The hand-rolled version had to invent `xorLow` — the partial value
after `k` steps — because the `ensures` value `xorN bits u C` is FALSE at every intermediate step
(`xorN k` zeroes the bits above `k`; the partial state does not).  Choosing that invariant is the
one part of a transplant `TRANSPLANT.md` calls *not mechanical*.  §12c deletes the question: the
loop is lowered to ONE `Gate` by `pcFold_eq_gateCom`, and `cuccaro_prepareConstRead_at_read`
(`CuccaroAddConst.lean:82`) — a theorem that already existed — is read per cell.

★ What the row now owes is exactly `TRANSPLANT.md`'s two obligations and nothing else:
  (A) the ENCODING BRIDGE — and it is `simp only [basisOf, wires_pc]`, ONE line, because
      `basisOf`'s `.ketE` arm (`QParamMeaning.lean:90`) IS a `writeBits` of the same value;
  (B) the OLD THEOREM per cell — 5 lines, of which 4 are index arithmetic.
`Gate.WellTyped` came free off the shelf (`cuccaro_prepareConstRead_wellTyped`), and the SEMANTICS
(obligation 2) never appears: no `c_eval` step survives into this file.

⚠ `xorLow`/`testBit_xorLow` are NOT deleted — `prepMasked` (§N.11) still states its fold with them. -/

/-! ## the cell, and the FOLD-IS-A-GATE bridge -/

noncomputable def pcCell (dim off B C : Nat) (k : Nat) : BaseCom dim :=
  if Nat.testBit C k then Com.embedU (BaseUCom.X (off + (B + 2*k + 2))) else Com.cskip

/-- ★★★★★ the corpus's `pcCell` FOLD **is** `cuccaro_prepareConstRead`, lowered.  This is
    obligation 1 of `TRANSPLANT.md` for the whole loop, and once it holds the loop's SEMANTICS is
    §12's `c_eval_gateCom` and nothing else — no `pcAct`, no per-cell basis lemma, no induction on
    the partial value.
    ⚠ `cond` is a `match`, not an `if`: `rw [hb]` on the SCRUTINEE; `if_pos` does not fire. -/
theorem pcFold_eq_gateCom (dim B C : Nat) : ∀ bits : Nat,
    (List.range bits).foldl (fun acc k => Com.useq acc (pcCell dim 0 B C k)) Com.cskip
      = gateCom dim (cuccaro_prepareConstRead bits B C) := by
  intro bits
  induction bits with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      show Com.useq _ (pcCell dim 0 B C m)
        = Com.useq (gateCom dim (cuccaro_prepareConstRead m B C))
            (gateCom dim (cond (C.testBit m) (Gate.X (B + 2 * m + 2)) Gate.I))
      congr 1
      unfold pcCell cond
      by_cases hb : Nat.testBit C m
      · rw [if_pos hb, hb]
        show Com.embedU (BaseUCom.X (0 + (B + 2*m + 2))) = _
        rw [Nat.zero_add]
        rfl
      · rw [if_neg hb]
        simp only [Bool.not_eq_true] at hb
        rw [hb]
        rfl

/-! ## the value the `ensures` names

⚠ `xorLow` and `testBit_xorLow` are NOT `prepConst`'s.  `prepMasked` (§N.11) runs the SAME loop
under an external control and states its fold with them (`pm_fold`, `:2867`), so they stay here
even though `prepConst` itself no longer needs them. -/

def xorLow : Nat → Nat → Nat → Nat
  | 0,     u, _ => u
  | k + 1, u, C => if Nat.testBit C k then (xorLow k u C) ^^^ 2^k else xorLow k u C

theorem testBit_xorLow (u C : Nat) :
    ∀ (k j : Nat), Nat.testBit (xorLow k u C) j
      = (Nat.testBit u j ^^ (if j < k then Nat.testBit C j else false)) := by
  intro k
  induction k with
  | zero => intro j; simp [xorLow]
  | succ m ih =>
      intro j
      show Nat.testBit (if Nat.testBit C m then (xorLow m u C) ^^^ 2^m else xorLow m u C) j = _
      by_cases hb : Nat.testBit C m
      · rw [if_pos hb, Nat.testBit_xor, Nat.testBit_two_pow, ih j]
        by_cases hjm : j = m
        · subst hjm; simp [hb]
        · have h1 : ¬ (m = j) := by omega
          rw [decide_eq_false h1]
          by_cases hlt : j < m
          · rw [if_pos hlt, if_pos (by omega)]; simp
          · rw [if_neg hlt, if_neg (by omega)]; simp
      · rw [if_neg hb, ih j]
        by_cases hjm : j = m
        · subst hjm
          rw [if_neg (by omega), if_pos (by omega)]
          simp only [Bool.not_eq_true] at hb
          rw [hb]
        · by_cases hlt : j < m
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]

abbrev pcBody : Circ :=
  Circ.ite (GPred.testBit (GExpr.var "cst") (GExpr.var "b"))
    (Circ.X (GExpr.add (GExpr.add (GExpr.var "base") (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
              (GExpr.lit 2)))
    Circ.skip

theorem pcCell_lower_F (dim bits B C k F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6) [("b", 0+k), ("bits", bits), ("base", B), ("cst", C)]
        pcBody).toBaseCom [] dim [("bits", bits), ("base", B), ("cst", C)] 0
      = some (pcCell dim 0 B C k) := by
  rw [Nat.zero_add]
  unfold pcCell
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.var "cst") (GExpr.var "b")).eval
        [("b", k), ("bits", bits), ("base", B), ("cst", C)] [] = true := hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    rfl
  · have hp : (GPred.testBit (GExpr.var "cst") (GExpr.var "b")).eval
        [("b", k), ("bits", bits), ("base", B), ("cst", C)] [] = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

abbrev pcBodyL (B C : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit C) (GExpr.var "b"))
    (Circ.X (GExpr.add (GExpr.add (GExpr.lit B) (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
              (GExpr.lit 2)))
    Circ.skip

theorem pcCell_lower_G (dim B C k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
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

theorem prepConst_lower_G (dim bits B C F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "prepConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit C]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pcCell dim 0 B C k)) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
            (pcBodyL B C)) bits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => pcCell_lower_G dim B C k F env venv) bits

theorem prepConst_lower_F (dim bits B C F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) [("bits", bits), ("base", B), ("cst", C)]
        (Circ.call "prepConst" [GExpr.var "bits", GExpr.var "base", GExpr.var "cst"]
          MapExpr.idM)).toBaseCom [] dim [("bits", bits), ("base", B), ("cst", C)] 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pcCell dim 0 B C k)) Com.cskip) :=
  prepConst_lower_G dim bits B C F _ _

theorem prepConst_lower (dim bits B C : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("bits", bits), ("base", B), ("cst", C)]
        (Circ.call "prepConst" [GExpr.var "bits", GExpr.var "base", GExpr.var "cst"]
          MapExpr.idM)).toBaseCom [] dim [("bits", bits), ("base", B), ("cst", C)] 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pcCell dim 0 B C k)) Com.cskip) :=
  prepConst_lower_F dim bits B C 0

theorem wires_pc (de : DefEnv) (F : Nat) (c : Ctx) (B bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.add (SExpr.var "base") (SExpr.lit 2))
          (SExpr.add (SExpr.add (SExpr.var "base") (SExpr.mul (SExpr.lit 2) (SExpr.var "bits")))
            (SExpr.lit 1)) (SExpr.lit 2))
      = strideWires (B+2) 2 bits := by
  rw [wires_strided_q de F c _ _ _ (B+2) (B+2*bits+1) 2
        (valN_add _ _ _ _ _ B 2 hb (valN_lit _ _ _ _))
        (valN_add _ _ _ _ _ (B+2*bits) 1
          (valN_add _ _ _ _ _ B (2*bits) hb
            (valN_mul _ _ _ _ _ 2 bits (valN_lit _ _ _ _) hn)) (valN_lit _ _ _ _))
        (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

theorem prepConst_binders : shPrepConstReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits")))] := rfl

theorem prepConst_assumes : shPrepConstReq.assumes
    = some { ket := .w (Writer.ketE (.var "u")
        (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
          (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits"))) (.lit 1))
          (.lit 2))) } := rfl

theorem prepConst_ensures : shPrepConstReq.ensures
    = some { ket := .w (Writer.ketE (SExpr.app "xorN" [.var "bits", .var "u", .var "cst"])
        (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
          (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits"))) (.lit 1))
          (.lit 2))) } := rfl

set_option maxHeartbeats 4000000 in
theorem prepConst_correct (F : Nat) (c : Ctx) (dim bits B C : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hdim : B + 2*bits + 1 ≤ dim) :
    specTriple shPrepConstReq shDefs (F + (bits+1)) c dim
      (gateCom dim (cuccaro_prepareConstRead bits B C)) := by
  refine specTriple_of_gate_transplant shPrepConstReq shDefs (F + (bits+1)) c dim
    (cuccaro_prepareConstRead bits B C) _ _
    (fun c' => writeBits (strideWires (B+2) 2 bits)
        (toN (SExpr.evalF shDefs (F + (bits+1)) c' (.var "u"))) (fun _ => false))
    prepConst_assumes prepConst_ensures rfl rfl
    (cuccaro_prepareConstRead_wellTyped bits B C dim (by omega)) ?_
  rw [prepConst_binders]
  intro ju hju
  set cc := c.withVar "u" ((ju : Nat) : ℂ) with hccx
  have hb : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "base") = (B : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hC : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "cst") = (C : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hcc)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hXN : toN (SExpr.evalF shDefs (F + (bits+1)) cc
      (SExpr.app "xorN" [.var "bits", .var "u", .var "cst"])) = xorNN bits ju C :=
    valN_toN (sh_xorN_value ju C bits F cc _ _ _ hn hu hC)
  refine ⟨?_, ?_⟩
  · -- (A) THE ENCODING BRIDGE.  `basisOf`'s `.ketE` arm IS a `writeBits` of exactly this value
    --     (`QParamMeaning.lean:90`), so the bridge is the BAND rewrite and nothing else.
    simp only [basisOf, wires_pc shDefs (F + (bits+1)) cc B bits (hb _) (hn _)]
  · -- (B) THE OLD THEOREM, PER CELL.  `cuccaro_prepareConstRead_at_read` (`CuccaroAddConst.lean:82`)
    --     IS the content; the corpus supplies only the band index and the `define` value.
    intro p hp
    simp only [writerCells, wires_pc shDefs (F + (bits+1)) cc B bits (hb _) (hn _), hXN,
               List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
    refine ⟨by simp only [hqe]; omega, ?_⟩
    -- ⚠ the two shelves index the SAME wire in two spellings: `cuccaro_prepareConstRead_at_read`
    --   wants `B + 2*j + 2` (the prior design's read position) and `writeBits_stride_at` wants
    --   `(B+2) + 2*j` (a stride band from `B+2`).  Both `rw`s are needed, in this order.
    simp only [hqe, valN_toN (hu _)]
    rw [show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega,
        cuccaro_prepareConstRead_at_read bits B C q.2 hlt,
        show B + 2 * q.2 + 2 = B + 2 + 2 * q.2 by omega,
        writeBits_stride_at (B+2) 2 ju (by omega) bits (fun _ => false) q.2 hlt,
        testBit_xorNN ju C bits q.2 hlt]

theorem prepConst_meets_its_spec (F : Nat) (c : Ctx) (dim bits B C : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hdim : B + 2*bits + 1 ≤ dim) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] 8 [("bits", bits), ("base", B), ("cst", C)]
            (Circ.call "prepConst" [GExpr.var "bits", GExpr.var "base", GExpr.var "cst"]
              MapExpr.idM)).toBaseCom [] dim [("bits", bits), ("base", B), ("cst", C)] 0
              = some Cm) :
    specTriple shPrepConstReq shDefs (F + (bits+1)) c dim Cm := by
  rw [prepConst_lower, pcFold_eq_gateCom] at hC2
  cases hC2
  exact prepConst_correct F c dim bits B C hnc hbc hcc hdim


/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering. -/
theorem prepConst_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((3 : Nat) : ℂ)) :
    specTriple shPrepConstReq shDefs (F + (2+1)) c 5
      (gateCom 5 (cuccaro_prepareConstRead 2 0 3)) :=
  prepConst_meets_its_spec F c 5 2 0 3 hnc hbc hcc (by omega) _
    (by rw [prepConst_lower 5 2 0 3, pcFold_eq_gateCom])


/-! ## §N.11 ★★★★★★ **THE `prepMasked` ROW** — the FIRST row whose `assumes` is a TENSOR

```
gadget prepMasked[q: base + 2*bits + 1](bits, base, cst, flag):
  for 0 <= b < bits:
    if (cst >> b) % 2 = 1:
      CX(flag, base+2*b+2)
```

★ `prepConst` (§N.10) with the `X` replaced by a `CX` off an EXTERNAL control.  Three things change,
and all three are the general shape of a controlled gadget:

1. **The base state is no longer `fun _ => false`.**  The `assumes` is
   `|f⟩_q[flag] ⊗ |u⟩_band` and `basisOf (.tensor l r) = basisOf r ∘ basisOf l`, so the band write
   sits ON TOP of the control write.  §9e's `update_writeBits_stride` was stated at the zero base;
   it is now stated at an ARBITRARY base — nothing in its proof ever used the zero.
2. **The control value must be shown INVARIANT.**  Every cell writes a band wire, and `flag` is off
   the band by the block's own `requires` (`∀ i < bits . flag ≠ base + 2*i + 2`), so
   `writeBits_stride_off` carries `init flag` through the whole fold.  ⚠ **Drop that `requires` and
   the row is FALSE, not merely unprovable** — a `flag` inside the band would be flipped by its own
   cascade.
3. **The loop's constant is the PRODUCT `f * cst`, not `cst`.**  Rather than case-split the whole
   row on `f`, `pm_fold` takes the constant ABSTRACTLY with
   `hCm : ∀ k, Nat.testBit Cm k = (Nat.testBit C k && init flag)` — one hypothesis that says
   "the branch fires iff the control is set".  The caller discharges it at `Cm := f * cst` by
   `interval_cases f` (the binder gives `f < 2`), and the loop value is then LITERALLY the
   `xorN(bits, u, f * cst)` the spec asks for, with no second bridge. -/

/-! ## the cell and its action -/

noncomputable def pmCell (dim off B C FL : Nat) (k : Nat) : BaseCom dim :=
  if Nat.testBit C k then Com.embedU (BaseUCom.CNOT (off + FL) (off + (B + 2*k + 2)))
  else Com.cskip

def pmAct (B C FL : Nat) (k : Nat) (f : BasisFn) : BasisFn :=
  if Nat.testBit C k then update f (B + 2*k + 2) (xor (f (B + 2*k + 2)) (f FL)) else f

theorem pmCell_basis (dim B C FL k : Nat) (ht : B + 2*k + 2 < dim) (hf : FL < dim)
    (hne : FL ≠ B + 2*k + 2) (f : BasisFn) :
    c_eval (pmCell dim 0 B C FL k) (pureOf dim f) = pureOf dim (pmAct B C FL k f) := by
  unfold pmCell pmAct
  by_cases hb : Nat.testBit C k
  · rw [if_pos hb, if_pos hb]
    have e1 : (0 : Nat) + FL = FL := by omega
    have e2 : (0 : Nat) + (B + 2*k + 2) = B + 2*k + 2 := by omega
    rw [e1, e2]
    exact c_eval_cx_basis dim FL (B + 2*k + 2) hf ht hne f
  · rw [if_neg hb, if_neg hb]
    exact c_eval_cskip_pure f

/-! ### ★★★★★★ the fold, POINTWISE — the form a COMPOSITE needs

⚠ The band form below says what the loop does to a state that IS a band write.  A composite's
mid-state is not: after `condAdd`'s adder runs, the `a` register holds `f * cst` but the whole
state is `Gate.applyNat …`, not a `writeBits`.  So the primitive characterisation has to be
POINTWISE — what the loop does at ONE wire, from ANY state — and the band form is then a
corollary of it rather than the other way round. -/

/-- ONE cell, at its own wire. -/
theorem pmAct_at (B C FL m : Nat) (X : BasisFn) :
    pmAct B C FL m X (B + 2*m + 2) = xor (X (B + 2*m + 2)) (Nat.testBit C m && X FL) := by
  unfold pmAct
  by_cases hb : Nat.testBit C m
  · rw [if_pos hb, update_eq, hb]; simp
  · rw [if_neg hb]
    simp only [Bool.not_eq_true] at hb
    rw [hb]; simp

/-- ONE cell, anywhere else. -/
theorem pmAct_off (B C FL m : Nat) (X : BasisFn) (w : Nat) (h : w ≠ B + 2*m + 2) :
    pmAct B C FL m X w = X w := by
  unfold pmAct
  by_cases hb : Nat.testBit C m
  · rw [if_pos hb, update_neq _ _ _ _ h]
  · rw [if_neg hb]

theorem pm_fold_off (B C FL : Nat) (g : BasisFn) (w : Nat) :
    ∀ k, (∀ i, i < k → w ≠ B + 2*i + 2) →
      ((List.range k).foldl (fun h i => pmAct B C FL i h) g) w = g w := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
      intro hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show (pmAct B C FL m _) w = g w
      rw [pmAct_off B C FL m _ w (hw m (by omega))]
      exact ih (fun i hi => hw i (by omega))

theorem pm_fold_at (B C FL : Nat) (g : BasisFn) :
    ∀ k j, j < k → (∀ i, i < k → FL ≠ B + 2*i + 2) →
      ((List.range k).foldl (fun h i => pmAct B C FL i h) g) (B + 2*j + 2)
        = xor (g (B + 2*j + 2)) (Nat.testBit C j && g FL) := by
  intro k
  induction k with
  | zero => intro j hj _; omega
  | succ m ih =>
      intro j hj hFL
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show (pmAct B C FL m _) (B + 2*j + 2) = _
      by_cases hjm : j = m
      · subst hjm
        rw [pmAct_at B C FL j _,
            pm_fold_off B C FL g _ j (fun i hi => by omega),
            pm_fold_off B C FL g FL j (fun i hi => hFL i (by omega))]
      · rw [pmAct_off B C FL m _ _ (by omega)]
        exact ih j (by omega) (fun i hi => hFL i (by omega))

/-- ★★★★★ the BAND form, now a COROLLARY of the pointwise pair. -/
theorem pm_fold (B C FL bits u : Nat) (init : BasisFn) (Cm : Nat)
    (hCm : ∀ k, Nat.testBit Cm k = (Nat.testBit C k && init FL))
    (hoff : ∀ i, i < bits → FL ≠ (B+2) + 2*i) :
    ∀ k, k ≤ bits →
      (List.range k).foldl (fun g i => pmAct B C FL i g)
          (writeBits (strideWires (B+2) 2 bits) u init)
        = writeBits (strideWires (B+2) 2 bits) (xorLow k u Cm) init := by
  intro k hk
  funext w
  have hFLk : ∀ i, i < k → FL ≠ B + 2*i + 2 := fun i hi => by
    have := hoff i (by omega); omega
  have hbaseFL : writeBits (strideWires (B+2) 2 bits) u init FL = init FL :=
    writeBits_stride_off (B+2) 2 u bits init FL hoff
  by_cases hw : ∃ j, j < bits ∧ w = B + 2*j + 2
  · obtain ⟨j, hj, rfl⟩ := hw
    have e : B + 2*j + 2 = (B+2) + 2*j := by omega
    have hbase : writeBits (strideWires (B+2) 2 bits) u init (B + 2*j + 2) = Nat.testBit u j := by
      rw [e]; exact writeBits_stride_at (B+2) 2 u (by omega) bits init j hj
    have hrhs : writeBits (strideWires (B+2) 2 bits) (xorLow k u Cm) init (B + 2*j + 2)
        = Nat.testBit (xorLow k u Cm) j := by
      rw [e]; exact writeBits_stride_at (B+2) 2 _ (by omega) bits init j hj
    rw [hrhs, testBit_xorLow]
    by_cases hjk : j < k
    · rw [pm_fold_at B C FL _ k j hjk hFLk, hbase, hbaseFL, if_pos hjk, hCm j]
    · rw [pm_fold_off B C FL _ _ k (fun i hi => by omega), hbase, if_neg hjk]
      simp
  · push_neg at hw
    rw [pm_fold_off B C FL _ w k (fun i hi => hw i (by omega)),
        writeBits_stride_off (B+2) 2 u bits init w (fun i hi => by have := hw i hi; omega),
        writeBits_stride_off (B+2) 2 _ bits init w (fun i hi => by have := hw i hi; omega)]





abbrev pmBody : Circ :=
  Circ.ite (GPred.testBit (GExpr.var "cst") (GExpr.var "b"))
    (Circ.CX (GExpr.var "flag")
      (GExpr.add (GExpr.add (GExpr.var "base") (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
        (GExpr.lit 2)))
    Circ.skip

theorem pmCell_lower_F (dim bits B C FL k F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6)
        [("b", 0+k), ("bits", bits), ("base", B), ("cst", C), ("flag", FL)]
        pmBody).toBaseCom [] dim
          [("bits", bits), ("base", B), ("cst", C), ("flag", FL)] 0
      = some (pmCell dim 0 B C FL k) := by
  rw [Nat.zero_add]
  unfold pmCell
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.var "cst") (GExpr.var "b")).eval
        [("b", k), ("bits", bits), ("base", B), ("cst", C), ("flag", FL)] [] = true := hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    rfl
  · have hp : (GPred.testBit (GExpr.var "cst") (GExpr.var "b")).eval
        [("b", k), ("bits", bits), ("base", B), ("cst", C), ("flag", FL)] [] = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

abbrev pmBodyL (B C FL : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit C) (GExpr.var "b"))
    (Circ.CX (GExpr.lit FL)
      (GExpr.add (GExpr.add (GExpr.lit B) (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
        (GExpr.lit 2)))
    Circ.skip

theorem pmCell_lower_G (dim B C FL k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
        (pmBodyL B C FL)).toBaseCom [] dim venv 0
      = some (pmCell dim 0 B C FL k) := by
  rw [Nat.zero_add]
  unfold pmCell
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = true := hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem prepMasked_lower_G (dim bits B C FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "prepMasked"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
            (pmBodyL B C FL)) bits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => pmCell_lower_G dim B C FL k F env venv) bits

theorem prepMasked_lower_F (dim bits B C FL F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8)
        [("bits", bits), ("base", B), ("cst", C), ("flag", FL)]
        (Circ.call "prepMasked"
          [GExpr.var "bits", GExpr.var "base", GExpr.var "cst", GExpr.var "flag"]
          MapExpr.idM)).toBaseCom [] dim
            [("bits", bits), ("base", B), ("cst", C), ("flag", FL)] 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip) :=
  prepMasked_lower_G dim bits B C FL F _ _

theorem prepMasked_lower (dim bits B C FL : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8
        [("bits", bits), ("base", B), ("cst", C), ("flag", FL)]
        (Circ.call "prepMasked"
          [GExpr.var "bits", GExpr.var "base", GExpr.var "cst", GExpr.var "flag"]
          MapExpr.idM)).toBaseCom [] dim
            [("bits", bits), ("base", B), ("cst", C), ("flag", FL)] 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip) :=
  prepMasked_lower_F dim bits B C FL 0

/-! ## the three PINS -/

theorem prepMasked_binders : shPrepMaskedReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))] := rfl

abbrev pmBand : Band :=
  Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
    (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits"))) (.lit 1)) (.lit 2)

theorem prepMasked_assumes : shPrepMaskedReq.assumes
    = some { ket := .w ((Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))).tensor
        (Writer.ketE (.var "u") pmBand)) } := rfl

theorem prepMasked_ensures : shPrepMaskedReq.ensures
    = some { ket := .w ((Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))).tensor
        (Writer.ketE (SExpr.app "xorN" [.var "bits", .var "u", SExpr.mul (.var "f") (.var "cst")])
          pmBand)) } := rfl

/-! ## the ROW -/

set_option maxHeartbeats 4000000 in
theorem prepMasked_correct (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hoff : ∀ i, i < bits → FL ≠ (B+2) + 2*i)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple shPrepMaskedReq shDefs (F + (bits+1)) c dim
      ((List.range bits).foldl (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip) := by
  refine specTriple_of_basis_relabel shPrepMaskedReq shDefs (F + (bits+1)) c dim _ _ _
    (fun c' => (List.range bits).foldl (fun g i => pmAct B C FL i g)
        (basisOf shDefs (F + (bits+1)) c'
          ((Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))).tensor
            (Writer.ketE (.var "u") pmBand)) (fun _ => false)))
    prepMasked_assumes prepMasked_ensures rfl rfl ?_
  rw [prepMasked_binders]
  intro ju hju jf hjf
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hccx
  have hb : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "base") = (B : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hC : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "cst") = (C : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hcc)
  have hFL : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "flag") = (FL : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hf : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "f") = ((jf : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjf2 : jf < 2 := by simpa [valN_toN (valN_lit shDefs (F + (bits+1))
    (c.withVar "u" ((ju : Nat) : ℂ)) 2)] using hjf
  -- the ASSUMES state, named
  have hpre : basisOf shDefs (F + (bits+1)) cc
      ((Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))).tensor
        (Writer.ketE (.var "u") pmBand)) (fun _ => false)
      = writeBits (strideWires (B+2) 2 bits) ju
          (update (fun _ => false) FL (Nat.testBit jf 0)) := by
    show basisOf shDefs (F + (bits+1)) cc (Writer.ketE (.var "u") pmBand)
        (basisOf shDefs (F + (bits+1)) cc
          (Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))) (fun _ => false)) = _
    simp only [basisOf, wires_one_q shDefs (F + (bits+1)) cc _ FL (hFL _),
               wires_pc shDefs (F + (bits+1)) cc B bits (hb _) (hn _),
               valN_toN (hu _), valN_toN (hf _), writeBits_one]
  have hinitFL : (update (fun _ => false) FL (Nat.testBit jf 0)) FL = Nat.testBit jf 0 := by
    simp [update]
  have hCm : ∀ k, Nat.testBit (jf * C) k
      = (Nat.testBit C k && (update (fun (_ : Nat) => false) FL (Nat.testBit jf 0)) FL) := by
    intro k
    rw [hinitFL]
    interval_cases jf <;> simp
  have hXN : toN (SExpr.evalF shDefs (F + (bits+1)) cc
      (SExpr.app "xorN" [.var "bits", .var "u", SExpr.mul (.var "f") (.var "cst")]))
      = xorNN bits ju (jf * C) :=
    valN_toN (sh_xorN_value ju (jf*C) bits F cc _ _ _ hn hu
      (fun f => valN_mul _ _ _ _ _ jf C (hf f) (hC f)))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_one_q shDefs (F + (bits+1)) cc _ FL (hFL _),
               wires_pc shDefs (F + (bits+1)) cc B bits (hb _) (hn _),
               hXN, valN_toN (hf _), List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hfd, ?_⟩
      simp only [hpre, pm_fold B C FL bits ju _ (jf*C) hCm hoff bits (le_refl bits)]
      rw [writeBits_stride_off (B+2) 2 _ bits _ FL hoff, hinitFL]
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hpre, pm_fold B C FL bits ju _ (jf*C) hCm hoff bits (le_refl bits)]
      rw [writeBits_stride_at (B+2) 2 (xorLow bits ju (jf*C)) (by omega) bits _ q.2 hlt,
          testBit_xorLow, if_pos hlt, testBit_xorNN ju (jf*C) bits q.2 hlt]
  · simp only [hpre]
    exact c_eval_loop_basis (dim := dim) (pmCell dim 0 B C FL) (pmAct B C FL)
      (List.range bits)
      (fun k hk f => by
        have hk2 := List.mem_range.mp hk
        exact pmCell_basis dim B C FL k (by omega) hfd
          (by have := hoff k hk2; omega) f)
      (writeBits (strideWires (B+2) 2 bits) ju (update (fun _ => false) FL (Nat.testBit jf 0)))

theorem prepMasked_meets_its_spec (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hoff : ∀ i, i < bits → FL ≠ (B+2) + 2*i)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] 8
            [("bits", bits), ("base", B), ("cst", C), ("flag", FL)]
            (Circ.call "prepMasked"
              [GExpr.var "bits", GExpr.var "base", GExpr.var "cst", GExpr.var "flag"]
              MapExpr.idM)).toBaseCom [] dim
              [("bits", bits), ("base", B), ("cst", C), ("flag", FL)] 0 = some Cm) :
    specTriple shPrepMaskedReq shDefs (F + (bits+1)) c dim Cm := by
  rw [prepMasked_lower] at hC2
  cases hC2
  exact prepMasked_correct F c dim bits B C FL hnc hbc hcc hfc hoff hdim hfd


/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering.  `flag = 5` is OFF the
    band `q[2, 5 : 2)` = wires 2, 4 — the side condition is DISCHARGED, not assumed. -/
theorem prepMasked_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((3 : Nat) : ℂ)) (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shPrepMaskedReq shDefs (F + (2+1)) c 6
      ((List.range 2).foldl (fun acc k => Com.useq acc (pmCell 6 0 0 3 5 k)) Com.cskip) :=
  prepMasked_meets_its_spec F c 6 2 0 3 5 hnc hbc hcc hfc
    (fun i hi => by interval_cases i <;> omega) (by omega) (by omega) _
    (prepMasked_lower 6 2 0 3 5)


/-! ### ★★★★★ the Cuccaro chains are LOCAL to their block — §12d's hypothesis, DISCHARGED

★ `[base, base + 2n + 1)` is exactly the window the gadget headers declare, so this is the
`q: base + 2*n + 1` of the `.prog` read as a THEOREM about the prior design's gate. -/

theorem cuccaro_MAJ_within (lo hi q : Nat) (h1 : lo ≤ q) (h2 : q + 2 < hi) :
    gWithin lo hi (cuccaro_MAJ q (q+1) (q+2)) :=
  ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
   ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
   ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩

theorem cuccaro_UMA_within (lo hi q : Nat) (h1 : lo ≤ q) (h2 : q + 2 < hi) :
    gWithin lo hi (cuccaro_UMA q (q+1) (q+2)) :=
  ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
   ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩

theorem cuccaro_MAJ_inv_within (lo hi q : Nat) (h1 : lo ≤ q) (h2 : q + 2 < hi) :
    gWithin lo hi (cuccaro_MAJ_inv q (q+1) (q+2)) :=
  ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
   ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩

theorem cuccaro_maj_chain_within : ∀ (n q lo hi : Nat), lo ≤ q → q + 2*n + 1 ≤ hi →
    gWithin lo hi (cuccaro_maj_chain n q) := by
  intro n
  induction n with
  | zero => intro q lo hi _ _; trivial
  | succ m ih =>
      intro q lo hi h1 h2
      exact ⟨cuccaro_MAJ_within lo hi q h1 (by omega), ih (q+2) lo hi (by omega) (by omega)⟩

theorem cuccaro_uma_chain_reverse_within : ∀ (n q lo hi : Nat), lo ≤ q → q + 2*n + 1 ≤ hi →
    gWithin lo hi (cuccaro_uma_chain_reverse n q) := by
  intro n
  induction n with
  | zero => intro q lo hi _ _; trivial
  | succ m ih =>
      intro q lo hi h1 h2
      exact ⟨ih (q+2) lo hi (by omega) (by omega), cuccaro_UMA_within lo hi q h1 (by omega)⟩

theorem cuccaro_maj_chain_inv_within : ∀ (n q lo hi : Nat), lo ≤ q → q + 2*n + 1 ≤ hi →
    gWithin lo hi (cuccaro_maj_chain_inv n q) := by
  intro n
  induction n with
  | zero => intro q lo hi _ _; trivial
  | succ m ih =>
      intro q lo hi h1 h2
      exact ⟨ih (q+2) lo hi (by omega) (by omega), cuccaro_MAJ_inv_within lo hi q h1 (by omega)⟩

theorem cuccaro_adder_within (n q lo hi : Nat) (h1 : lo ≤ q) (h2 : q + 2*n + 1 ≤ hi) :
    gWithin lo hi (cuccaro_n_bit_adder_full n q) :=
  ⟨cuccaro_maj_chain_within n q lo hi h1 h2,
   cuccaro_uma_chain_reverse_within n q lo hi h1 h2⟩


/-! ## §N.12 ★★★★★★ **THE FIRST COMPOSITE LOWERING** — `condAdd` = `prepMasked ⨾ adder ⨾ prepMasked`

```
gadget condAdd[q: base + 2*bits + 1](bits, base, cst, flag):
  prepMasked(bits, base, cst, flag) @ id()
  adder(bits, base) @ id()
  prepMasked(bits, base, cst, flag) @ id()
```

★ Three quotes of an env-general pin and two uses of §13's `toBaseCom_seq`.  No `rfl` over the
composite, no re-derivation of either child.

⚠ **THE THREE STATEMENTS DO NOT ELABORATE AT THE SAME FUEL.**  `instantiate`'s `.seq` arm
DECREMENTS (`elab_seq` is a homomorphism `f+1 ↦ f`, not at a fixed fuel), and the body is parsed
RIGHT-nested as `s₁ ⨾ (s₂ ⨾ s₃)`.  So from an outer `F+11`: the body is at `F+10`, `s₁` at `F+9`,
and `s₂`/`s₃` at `F+8`.  A pin fixed at one fuel cannot serve all three positions — which is the
whole reason the pins had to open in `F` first. -/

theorem condAdd_lower_G (dim bits B C FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+11) env
        (Circ.call "condAdd"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq
          ((List.range bits).foldl
            (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip)
          (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
            ((List.range bits).foldl
              (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip))) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt shGadgets [] (F+9) env
            (Circ.call "prepMasked"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt shGadgets [] (F+8) env
              (Circ.call "adder" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
            (FormalRV.QParam.elabAt shGadgets [] (F+8) env
              (Circ.call "prepMasked"
                [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
                MapExpr.idM)))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (prepMasked_lower_G dim bits B C FL (F+1) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (adder_lower_G dim bits B F env venv)
      (prepMasked_lower_G dim bits B C FL F env venv))


/-! ## §N.13 ★★★★★★ **THE `condAdd` ROW** — the corpus's FIRST COMPOSITE, and what it cost

★ The whole row is: the parse (§N.12), §13's `c_eval_useq_basis` applied twice, and THREE state
facts.  No new mathematics about addition — `cuccaro_adder_correct_full` is quoted verbatim.

    s₀  the parsed `assumes`      = `cuccaro_input_F B false 0 u` with the CONTROL written on top
    s₁  after the first `prepMasked`  = the same with `a := f * cst`   — `input_F_a_congr`
    s₂  after the adder             = `update A flag (f)`             — §12d `applyNat_update_out`
    s₃  after the second `prepMasked` — the `a` register XORs BACK TO ZERO

⚠ **THE UNCOMPUTE IS WHY THE `Cm`-ABSTRACT `pm_fold` MATTERED.**  Both `prepMasked` calls run the
SAME loop, but the first sees `a = 0` and loads `f*cst`, and the second sees `a = f*cst` and clears
it.  Reading the loop as "writes `xorN(bits, a, f*cst)`" covers both only because the constant is
taken abstractly; a lemma phrased as "loads `f*cst`" would have needed a second, different lemma
for the uncompute.

⚠ **`f * cst` IS THE REASON THE BINDER BOUND IS LOAD-BEARING, AGAIN.**  `input_F_a_congr` says the
encoding does not depend on `a` off the `a`-band — but ONLY because both candidates (`0` and
`f * cst`) fit in `2^bits`, which needs `cst < 2^bits` from `requires` and `f < 2` from the binder.
Drop either and the bridge is FALSE past the band, not merely unprovable. -/

abbrev pmF (B C FL bits : Nat) (g : BasisFn) : BasisFn :=
  (List.range bits).foldl (fun h i => pmAct B C FL i h) g

abbrev caBand (lo hi : SExpr) : Band := Band.strided Space.q lo hi (SExpr.lit 2)

/-- §N.13 uses the pointwise pair through `pmF`; `abbrev` is reducible but `rw` still needs the
    syntactic shape, so these two are the shape it needs. -/
theorem pmF_off (B C FL bits : Nat) (g : BasisFn) (w : Nat)
    (h : ∀ i, i < bits → w ≠ B + 2*i + 2) : pmF B C FL bits g w = g w :=
  pm_fold_off B C FL g w bits h

theorem pmF_at (B C FL bits : Nat) (g : BasisFn) (j : Nat) (hj : j < bits)
    (h : ∀ i, i < bits → FL ≠ B + 2*i + 2) :
    pmF B C FL bits g (B + 2*j + 2) = xor (g (B + 2*j + 2)) (Nat.testBit C j && g FL) :=
  pm_fold_at B C FL g bits j hj h


theorem condAdd_binders : shCondAddReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))] := rfl

abbrev caOdd : Band :=
  caBand (SExpr.add (.var "base") (.lit 1))
    (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits")))

abbrev caEven : Band :=
  caBand (SExpr.add (.var "base") (.lit 2))
    (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits"))) (.lit 1))

abbrev caAssumesW : Writer :=
  (((Writer.ketConst false (Band.one Space.q (.var "base"))).tensor
      (Writer.ketE (.var "u") caOdd)).tensor
    (Writer.ketConst false caEven)).tensor
    (Writer.ketE (.var "f") (Band.one Space.q (.var "flag")))

/-- ★★★★★★ the `condAdd` ensures writer, OPEN IN THE `cst` SLOT.
    ⚠ `condSub`'s parsed `assumes` is BYTE-IDENTICAL to `condAdd`'s and its `ensures` differs in
    exactly this one sub-expression (`2^bits - N` instead of `cst`).  The row is therefore a
    PARAMETERISATION, not a second proof — which is the general move for any gadget that is another
    gadget at a different argument. -/
abbrev caEnsuresWG (Ce : SExpr) : Writer :=
  (((Writer.ketConst false (Band.one Space.q (.var "base"))).tensor
      (Writer.ketE
        (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "f") Ce))
          (SExpr.pow (.lit 2) (.var "bits"))) caOdd)).tensor
    (Writer.ketConst false caEven)).tensor
    (Writer.ketE (.var "f") (Band.one Space.q (.var "flag")))

abbrev caEnsuresW : Writer := caEnsuresWG (.var "cst")

theorem condAdd_assumes : shCondAddReq.assumes = some { ket := Ket.w caAssumesW } := rfl

theorem condAdd_ensures : shCondAddReq.ensures = some { ket := Ket.w caEnsuresW } := rfl

theorem wires_ca_odd (de : DefEnv) (F : Nat) (c : Ctx) (B bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c caOdd = strideWires (B+1) 2 bits := by
  rw [wires_strided_q de F c _ _ _ (B+1) (B+2*bits) 2
        (valN_add _ _ _ _ _ B 1 hb (valN_lit _ _ _ _))
        (valN_add _ _ _ _ _ B (2*bits) hb
          (valN_mul _ _ _ _ _ 2 bits (valN_lit _ _ _ _) hn))
        (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

/-- ⚠ the `a` register is the ONLY place `cuccaro_input_F` reads its first argument, and only on
    wires `B + 2*i + 2`.  Off that band the encoding does not depend on `a` at all — provided both
    candidates fit in `2^bits`, which is where the binder/`requires` bounds earn their keep. -/
theorem input_F_a_congr (B bits a a' b w : Nat) (ha : a < 2^bits) (ha' : a' < 2^bits)
    (hne : ∀ i, i < bits → w ≠ B + 2*i + 2) :
    cuccaro_input_F B false a b w = cuccaro_input_F B false a' b w := by
  by_cases h1 : w < B
  · simp [cuccaro_input_F, h1]
  · by_cases h2 : w - B = 0
    · simp [cuccaro_input_F, h1, h2]
    · by_cases h3 : (w - B) % 2 = 1
      · simp [cuccaro_input_F, h1, h2, h3]
      · have hm : bits ≤ (w - B - 2) / 2 := by
          by_contra hc
          exact hne ((w - B - 2) / 2) (by omega) (by omega)
        simp only [cuccaro_input_F, if_neg h1, h2, if_false, if_neg h3,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hm)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by omega) hm))]

/-- ★★★★★★ the ASSUMES state of `condAdd` IS Cuccaro's encoding with the `a` register CLEARED and
    the control qubit written on top. -/
theorem condAdd_basisOf (F : Nat) (c : Ctx) (B bits FL ju jf : Nat)
    (hb : SExpr.evalF shDefs F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hu : SExpr.evalF shDefs F c (SExpr.var "u") = ((ju : Nat) : ℂ))
    (hf : SExpr.evalF shDefs F c (SExpr.var "f") = ((jf : Nat) : ℂ))
    (hfl : SExpr.evalF shDefs F c (SExpr.var "flag") = (FL : ℂ))
    (hju : ju < 2^bits) :
    basisOf shDefs F c caAssumesW (fun _ => false)
      = update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0) := by
  show writeBits (Band.wires shDefs F c (Band.one Space.q (.var "flag")))
        (toN (SExpr.evalF shDefs F c (SExpr.var "f")))
        ((Band.wires shDefs F c caEven).foldl (fun g q => setAt g q false)
          (writeBits (Band.wires shDefs F c caOdd)
            (toN (SExpr.evalF shDefs F c (SExpr.var "u")))
            ((Band.wires shDefs F c (Band.one Space.q (.var "base"))).foldl
              (fun g q => setAt g q false) (fun _ => false)))) = _
  rw [wires_one_q shDefs F c _ FL hfl, wires_one_q shDefs F c _ B hb,
      wires_ca_odd shDefs F c B bits hb hn, wires_pc shDefs F c B bits hb hn,
      valN_toN hu, valN_toN hf, writeBits_one]
  have hz1 : ([B].foldl (fun g q => setAt g q false) (fun _ => false)) = (fun _ => false) := by
    funext x; simp [setAt]
  rw [hz1]
  funext w
  by_cases hwFL : w = FL
  · subst hwFL; rw [update_eq, update_eq]
  · rw [update_neq _ _ _ _ hwFL, update_neq _ _ _ _ hwFL]
    by_cases hev : ∃ i, i < bits ∧ w = B + 2*i + 2
    · obtain ⟨i, hi, rfl⟩ := hev
      rw [foldl_setAtC_mem false _ _ _
            (by have : B + 2*i + 2 = (B+2) + 2*i := by omega
                rw [this]
                exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩),
          cuccaro_input_F_at_a B i false 0 ju]
      simp
    · push_neg at hev
      rw [foldl_setAtC_notMem false _ _ _
            (by intro q hq hqw
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
                exact hev i (List.mem_range.mp hi) (by omega))]
      by_cases hod : ∃ i, i < bits ∧ w = B + 2*i + 1
      · obtain ⟨i, hi, rfl⟩ := hod
        rw [show B + 2*i + 1 = (B+1) + 2*i by omega,
            writeBits_stride_at (B+1) 2 ju (by omega) bits _ i hi,
            show (B+1) + 2*i = B + 2*i + 1 by omega,
            cuccaro_input_F_at_b B i false 0 ju]
      · push_neg at hod
        rw [writeBits_stride_off (B+1) 2 ju bits _ w
              (fun i hi => by have := hod i hi; omega)]
        -- off every band: both sides are `false`
        unfold cuccaro_input_F
        by_cases h1 : w < B
        · rw [if_pos h1]
        · rw [if_neg h1]
          by_cases h2 : w - B = 0
          · simp [h2]
          · simp only [h2, if_false]
            by_cases h3 : (w - B) % 2 = 1
            · rw [if_pos h3]
              have hm : bits ≤ (w - B - 1) / 2 := by
                by_contra hc
                exact hod ((w - B - 1) / 2) (by omega) (by omega)
              exact (Nat.testBit_lt_two_pow
                (lt_of_lt_of_le hju (Nat.pow_le_pow_right (by omega) hm))).symm
            · rw [if_neg h3]
              simp

noncomputable abbrev caPM (dim B C FL bits : Nat) : BaseCom dim :=
  (List.range bits).foldl (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE `condAdd` SHAPE**, stated once for every block that HAS it.  The `cst` slot is an
    arbitrary `SExpr`; everything else — binders, `assumes`, the three bands, the control — is pinned
    by the caller's own `rfl`s.  `condAdd` and `condSub` are both instances. -/
theorem condAdd_shape_correct (b : SpecBlock) (Ce : SExpr)
    (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hBin : b.binders
      = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))])
    (hA : b.assumes = some { ket := Ket.w caAssumesW })
    (hE : b.ensures = some { ket := Ket.w (caEnsuresWG Ce) })
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hCe : ∀ x y : ℂ, SExpr.evalF shDefs F ((c.withVar "u" x).withVar "f" y) Ce = (C : ℂ))
    (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hCb : C < 2^bits) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple b shDefs F c dim
      (Com.useq (caPM dim B C FL bits)
        (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
          (caPM dim B C FL bits))) := by
  have hoffb : ∀ i, i < bits → FL ≠ B + 2*i + 2 := fun i hi => by omega
  refine specTriple_of_basis_relabel b shDefs F c dim _ _ _
    (fun c' => pmF B C FL bits (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
        (pmF B C FL bits (basisOf shDefs F c' caAssumesW (fun _ => false)))))
    hA hE rfl rfl ?_
  rw [hBin]
  intro ju hju jf hjf
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hccx
  have hb : SExpr.evalF shDefs F cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : SExpr.evalF shDefs F cc (SExpr.var "bits") = (bits : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hCeq : SExpr.evalF shDefs F cc Ce = (C : ℂ) := by rw [hccx]; exact hCe _ _
  have hFLe : SExpr.evalF shDefs F cc (SExpr.var "flag") = (FL : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc)
  have hu : SExpr.evalF shDefs F cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hfv : SExpr.evalF shDefs F cc (SExpr.var "f") = ((jf : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < 2^bits := by
    rw [valN_toN (valN_pow shDefs F c _ _ 2 bits (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hnc))] at hju
    exact hju
  have hjf2 : jf < 2 := by
    simpa [valN_toN (valN_lit shDefs F (c.withVar "u" ((ju : Nat) : ℂ)) 2)] using hjf
  have hfCb : jf * C < 2^bits := by
    interval_cases jf
    · simpa using Nat.two_pow_pos bits
    · simpa using hCb
  have hbitJC : ∀ k, Nat.testBit (jf * C) k = (Nat.testBit C k && Nat.testBit jf 0) := by
    intro k; interval_cases jf <;> simp
  -- STATE 0: the parsed `assumes`
  have hs0 := condAdd_basisOf F cc B bits FL ju jf hb hn hu hfv hFLe hjuN
  -- STATE 1: the first `prepMasked` LOADS `f * cst` into the `a` register
  have hs1 : pmF B C FL bits (update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0))
      = update (cuccaro_input_F B false (jf*C) ju) FL (Nat.testBit jf 0) := by
    funext w
    by_cases hwFL : w = FL
    · rw [hwFL, pmF_off B C FL bits _ FL (fun i hi => hoffb i hi), update_eq, update_eq]
    · by_cases hev : ∃ j, j < bits ∧ w = B + 2*j + 2
      · obtain ⟨j, hj, rfl⟩ := hev
        rw [pmF_at B C FL bits _ j hj (fun i hi => hoffb i hi),
            update_neq _ _ _ _ hwFL, update_neq _ _ _ _ hwFL, update_eq,
            cuccaro_input_F_at_a B j false 0 ju, cuccaro_input_F_at_a B j false (jf*C) ju,
            hbitJC j]
        simp
      · push_neg at hev
        rw [pmF_off B C FL bits _ w (fun i hi => hev i hi),
            update_neq _ _ _ _ hwFL, update_neq _ _ _ _ hwFL]
        exact input_F_a_congr B bits 0 (jf*C) ju w (Nat.two_pow_pos bits) hfCb hev
  -- the PRIOR theorem, and the LOCALITY that lets the flag ride through it
  have hfull := cuccaro_adder_correct_full bits B (jf*C) ju hfCb hjuN
  have hwt : Gate.WellTyped dim (cuccaro_n_bit_adder_full bits B) :=
    gate_wellTyped_mono hfull.1 (by omega)
  have hs2 : Gate.applyNat (cuccaro_n_bit_adder_full bits B)
        (update (cuccaro_input_F B false (jf*C) ju) FL (Nat.testBit jf 0))
      = update (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
          (cuccaro_input_F B false (jf*C) ju)) FL (Nat.testBit jf 0) :=
    applyNat_update_out B (B + 2*bits + 1) _
      (cuccaro_adder_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)) _ FL _ hFLout
  set A := Gate.applyNat (cuccaro_n_bit_adder_full bits B) (cuccaro_input_F B false (jf*C) ju)
    with hA
  have hV : toN (SExpr.evalF shDefs F cc
      (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "f") Ce))
        (SExpr.pow (.lit 2) (.var "bits")))) = (ju + jf*C) % 2^bits :=
    valN_toN (valN_mod _ _ _ _ _ (ju + jf*C) (2^bits)
      (valN_add _ _ _ _ _ ju (jf*C) hu (valN_mul _ _ _ _ _ jf C hfv hCeq))
      (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _) hn) (Nat.two_pow_pos bits))
  have hpm : ∀ f, c_eval (caPM dim B C FL bits) (pureOf dim f)
      = pureOf dim (pmF B C FL bits f) := fun f =>
    c_eval_loop_basis (dim := dim) (pmCell dim 0 B C FL) (pmAct B C FL) (List.range bits)
      (fun k hk g => pmCell_basis dim B C FL k
        (by have := List.mem_range.mp hk; omega) hfd
        (by have := hoffb k (List.mem_range.mp hk); omega) g) f
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_one_q shDefs F cc _ B hb,
               wires_one_q shDefs F cc _ FL hFLe,
               wires_ca_odd shDefs F cc B bits hb hn,
               wires_pc shDefs F cc B bits hb hn,
               hV, valN_toN hfv, List.mem_append] at hp
    simp only [hs0, hs1, hs2, ← hA]
    rcases hp with ((hp | hp) | hp) | hp
    · -- the CARRY wire, restored to 0
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨by omega, ?_⟩
      rw [pmF_off B C FL bits _ B (fun i hi => by omega),
          update_neq _ _ _ _ (by omega : B ≠ FL)]
      exact hfull.2.2.2
    · -- the SUM band
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega]
      rw [pmF_off B C FL bits _ (B + 2*q.2 + 1) (fun i hi => by omega),
          update_neq _ _ _ _ (by omega : B + 2*q.2 + 1 ≠ FL)]
      have h := cuccaro_target_val_testBit bits B A q.2 hlt
      rw [hfull.2.1] at h
      rw [← h, Nat.add_comm (jf*C) ju]
    · -- the `a` register, UNCOMPUTED by the second `prepMasked`
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega]
      rw [pmF_at B C FL bits _ q.2 hlt (fun i hi => hoffb i hi), update_eq,
          update_neq _ _ _ _ (by omega : B + 2*q.2 + 2 ≠ FL)]
      have h := cuccaro_read_val_testBit bits B A q.2 hlt
      rw [hfull.2.2.1] at h
      rw [← h, hbitJC q.2]
      cases Nat.testBit C q.2 <;> cases Nat.testBit jf 0 <;> simp
    · -- the CONTROL, untouched throughout
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hfd, ?_⟩
      rw [pmF_off B C FL bits _ FL (fun i hi => hoffb i hi), update_eq]
  · -- the CHANNEL: §13, twice
    simp only [hs0]
    exact c_eval_useq_basis _ _ _ _ hpm
      (fun g => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hwt) hpm g) _

/-- ★ `condAdd` is the shape at `Ce = cst`. -/
theorem condAdd_correct (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hCb : C < 2^bits) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple shCondAddReq shDefs F c dim
      (Com.useq (caPM dim B C FL bits)
        (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
          (caPM dim B C FL bits))) :=
  condAdd_shape_correct shCondAddReq (.var "cst") F c dim bits B C FL
    condAdd_binders condAdd_assumes condAdd_ensures hnc hbc
    (fun _ _ => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hcc))
    hfc hCb hFLout hdim hfd

/-- ★★★★★★ **THE TWO HALVES MEET** for `condAdd` — the corpus's first COMPOSITE row.
    ⚠ `G` (the elaboration fuel) and `F` (the spec fuel) are INDEPENDENT: the parse needs enough
    fuel to inline three statements, the obligation needs none at all because `condAdd`'s value
    expression calls no `define`. -/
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
  exact condAdd_correct F c dim bits B C FL hnc hbc hcc hfc hCb hFLout hdim hfd

/-- ⚠⚠ ANTI-VACUITY at a real setting, with `hC` taken from the corpus's own lowering.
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


/-! ## §N.14 ★★★★★★ **`condSub`** — a row with NO PROOF, only a PARAMETERISATION

```
gadget condSub[q: base + 2*bits + 1](bits, base, N, flag):
  condAdd(bits, base, 2^(bits)-N, flag) @ id()
```

★ `condSub`'s parsed `assumes` is BYTE-IDENTICAL to `condAdd`'s, and its `ensures` differs in exactly
one sub-expression: `2^bits - N` where `condAdd` has `cst`.  So the whole row is
`condAdd_shape_correct` at `Ce := 2^bits - N`, plus `condAdd_lower_G` at `C := 2^bits - N` — the
lowering is DEFEQ because `elabAt` literalises the arguments, so the caller's `2^(bits)-N`
expression and the literal `2^bits - N` reduce to the same term in one step.

★ **This is the general move for a gadget that IS another gadget at a different argument**, and the
only reason it works is that the shape lemma was stated over the `cst` SLOT rather than over
`.var "cst"`.  `0 < N` and `N ≤ 2^bits` (both from `requires`) are what make `2^bits - N < 2^bits`
and what `valN_sub` needs — the truncated subtraction agrees with the ℂ-valued one only there. -/

abbrev csCst : SExpr := SExpr.sub (SExpr.pow (.lit 2) (.var "bits")) (.var "N")

theorem condSub_binders : shCondSubReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))] := rfl

theorem condSub_assumes : shCondSubReq.assumes = some { ket := Ket.w caAssumesW } := rfl

theorem condSub_ensures : shCondSubReq.ensures = some { ket := Ket.w (caEnsuresWG csCst) } := rfl

theorem condSub_lower_G (dim bits B N FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+12) env
        (Circ.call "condSub"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (caPM dim B (2^bits - N) FL bits)
          (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
            (caPM dim B (2^bits - N) FL bits))) :=
  condAdd_lower_G dim bits B (2^bits - N) FL F env venv

theorem condSub_correct (F : Nat) (c : Ctx) (dim bits B N FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple shCondSubReq shDefs F c dim
      (Com.useq (caPM dim B (2^bits - N) FL bits)
        (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
          (caPM dim B (2^bits - N) FL bits))) :=
  condAdd_shape_correct shCondSubReq csCst F c dim bits B (2^bits - N) FL
    condSub_binders condSub_assumes condSub_ensures hnc hbc
    (fun _ _ => valN_sub _ _ _ _ _ (2^bits) N
      (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _)
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc)))
      (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc)) hNb)
    hfc (by have := Nat.two_pow_pos bits; omega) hFLout hdim hfd

theorem condSub_meets_its_spec (F : Nat) (c : Ctx) (dim bits B N FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+12) env
            (Circ.call "condSub"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCondSubReq shDefs F c dim Cm := by
  rw [condSub_lower_G] at hC2
  cases hC2
  exact condSub_correct F c dim bits B N FL hnc hbc hNc hfc hN0 hNb hFLout hdim hfd

theorem condSub_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ)) (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shCondSubReq shDefs F c 6
      (Com.useq (caPM 6 0 (2^2 - 3) 5 2)
        (Com.useq (gateCom 6 (cuccaro_n_bit_adder_full 2 0)) (caPM 6 0 (2^2 - 3) 5 2))) :=
  condSub_meets_its_spec F c 6 2 0 3 5 hnc hbc hNc hfc (by omega) (by norm_num)
    (Or.inr (by omega)) (by omega) (by omega) 0 [] [] _ (condSub_lower_G 6 2 0 3 5 0 [] [])


/-! ## §N.15 ★★★★★★ **`compareConst`** — the MATHEMATICS WAS ALREADY PROVED

```
gadget compareConst[q: base + 2*bits + 1](bits, base, N, flag):
  prepConst(bits, base, 2^(bits)-N) @ id()
  majChain(bits, base) @ id()
  CX(base+2*bits, flag)
  majChainInv(bits, base) @ id()
  prepConst(bits, base, 2^(bits)-N) @ id()
```

★★ `FormalRV/Arithmetic/Cuccaro/CuccaroCompare.lean` defines

    cuccaro_compareConstForwardGate bits q N
      = seq (cuccaro_prepareConstRead bits q (2^bits - N)) (cuccaro_maj_chain bits q)

which **IS** this gadget's first two statements, and proves `cuccaro_compareConstForward_top_carry`:
the wire at `q + 2*bits` holds `decide (N ≤ x)`.  So the row needed NO new mathematics — not the
two's-complement trick, not the carry-out identity.  Three BRIDGES make the fit exact:

* `pcFold_eq_gateCom` — the corpus's `pcCell` fold IS `gateCom dim (cuccaro_prepareConstRead …)`.
  ⚠ `cond` is a `match`, not an `if`: `rw [hb]` on the SCRUTINEE; `if_pos` does not fire.
* `prepareConstRead_involutive` — it is a wall of `X`s, so statement 5 undoes statement 1.
* `prepareConstRead_within` — `gWithin`, so §12d applies to the whole forward gate.

★ The state chain is four rewrites, and §12d does the work TWICE: the mid-body `CX` writes only
`flag`, which `requires` puts OFF the block, so it rides through the forward gate AND through the
uncompute untouched.  `cuccaro_maj_chain_inv_after_chain_eq_id` then collapses statements 2 and 4,
and involutivity collapses 1 and 5, leaving exactly `update (input) flag (f ⊕ decide (N ≤ u))`.

⚠ The obligation's flag value is `f ⊕ cmpGE(u, N)`, and `Nat.testBit (cmpGEN u N) 0` is
`decide (N ≤ u)` — the `define` and the prior theorem meet at the BIT, not at the number. -/

/-! ## the three BRIDGES to `CuccaroCompare` -/

theorem prepareConstRead_involutive (bits B C : Nat) (f : BasisFn) :
    Gate.applyNat (cuccaro_prepareConstRead bits B C)
      (Gate.applyNat (cuccaro_prepareConstRead bits B C) f) = f := by
  funext q
  by_cases hq : ∃ j, j < bits ∧ q = B + 2*j + 2
  · obtain ⟨j, hj, rfl⟩ := hq
    rw [cuccaro_prepareConstRead_at_read bits B C j hj,
        cuccaro_prepareConstRead_at_read bits B C j hj]
    cases f (B + 2*j + 2) <;> cases Nat.testBit C j <;> simp
  · push_neg at hq
    rw [cuccaro_prepareConstRead_at_other bits B C q hq,
        cuccaro_prepareConstRead_at_other bits B C q hq]

theorem prepareConstRead_within (lo hi B C : Nat) : ∀ bits : Nat,
    lo ≤ B → B + 2*bits + 1 ≤ hi → gWithin lo hi (cuccaro_prepareConstRead bits B C) := by
  intro bits
  induction bits with
  | zero => intro _ _; trivial
  | succ m ih =>
      intro h1 h2
      refine ⟨ih h1 (by omega), ?_⟩
      unfold cond
      by_cases hb : Nat.testBit C m
      · rw [hb]; exact ⟨by omega, by omega⟩
      · simp only [Bool.not_eq_true] at hb
        rw [hb]; trivial

/-! ## the `cmpGE` value chain -/

def cmpGEN (x y : Nat) : Nat := if y ≤ x then 1 else 0

theorem sh_cmpGE_lookup : shDefs.find? (fun p => p.1 == "cmpGE")
    = some ("cmpGE", { params := ["x","y"],
                       body := SExpr.iteCmp CmpOp.le (.var "y") (.var "x") (.lit 1) (.lit 0) }) :=
  rfl

theorem sh_cmpGE_unfold (F : Nat) (c : Ctx) (X Y : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "cmpGE" [X, Y])
      = SExpr.evalF shDefs F
          { c with vars := [("x", SExpr.evalF shDefs F c X),
                            ("y", SExpr.evalF shDefs F c Y)] ++ c.vars }
          (SExpr.iteCmp CmpOp.le (.var "y") (.var "x") (.lit 1) (.lit 0)) := by
  conv_lhs => rw [SExpr.evalF]
  rw [sh_cmpGE_lookup]
  rfl

theorem sh_cmpGE_value (F : Nat) (c : Ctx) (X Y : SExpr) (x y : Nat)
    (hx : SExpr.evalF shDefs F c X = (x : ℂ))
    (hy : SExpr.evalF shDefs F c Y = (y : ℂ)) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "cmpGE" [X, Y]) = ((cmpGEN x y : Nat) : ℂ) := by
  rw [sh_cmpGE_unfold, hx, hy]
  set c' : Ctx := { c with vars := [("x", (x:ℂ)), ("y", (y:ℂ))] ++ c.vars } with hc'
  refine valN_iteCmp_le shDefs F c' _ _ _ _ y x (cmpGEN x y)
    (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) ?_ ?_
  · intro h; rw [show cmpGEN x y = 1 by unfold cmpGEN; rw [if_pos h]]; exact valN_lit _ _ _ _
  · intro h; rw [show cmpGEN x y = 0 by unfold cmpGEN; rw [if_neg h]]; exact valN_lit _ _ _ _

theorem testBit_cmpGEN (x y : Nat) : Nat.testBit (cmpGEN x y) 0 = decide (y ≤ x) := by
  unfold cmpGEN
  by_cases h : y ≤ x <;> simp [h]

/-! ## the CX statement -/

def ccAct (B bits FL : Nat) (f : BasisFn) : BasisFn :=
  update f FL (xor (f FL) (f (B + 2*bits)))

theorem ccCX_basis (dim B bits FL : Nat) (hc : B + 2*bits < dim) (ht : FL < dim)
    (hne : B + 2*bits ≠ FL) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL)) (pureOf dim f)
      = pureOf dim (ccAct B bits FL f) :=
  c_eval_cx_basis dim (B + 2*bits) FL hc ht hne f

/-- ★★★★ a bare `CX` at two LITERAL wires — `ccCX_lower` was this at one fixed control. -/
theorem cxLit_lower_G (dim A T F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+1) env
        (Circ.CX (GExpr.lit A) (GExpr.lit T))).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.CNOT A T)) := by
  show some (Com.embedU (BaseUCom.CNOT (0+A) (0+T))) = _
  simp only [Nat.zero_add]

theorem ccCX_lower (dim B bits FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+1) env
        (Circ.CX (GExpr.lit (B + 2*bits)) (GExpr.lit FL))).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL)) :=
  cxLit_lower_G dim (B + 2*bits) FL F env venv

/-! ## the LOWERING -/

abbrev ccPrep (bits B N : Nat) : Gate := cuccaro_prepareConstRead bits B (2^bits - N)

theorem compareConst_lower_G (dim bits B N FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+13) env
        (Circ.call "compareConst"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (gateCom dim (ccPrep bits B N))
          (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
            (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
              (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
                (gateCom dim (ccPrep bits B N)))))) := by
  have hpc : ∀ G : Nat,
      (FormalRV.QParam.elabAt shGadgets [] (G+8) env
        (Circ.call "prepConst"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit (2^bits - N)] MapExpr.idM)).toBaseCom
            [] dim venv 0 = some (gateCom dim (ccPrep bits B N)) := by
    intro G
    rw [prepConst_lower_G dim bits B (2^bits - N) G env venv, pcFold_eq_gateCom]
  show (Circ.seq
          (FormalRV.QParam.elabAt shGadgets [] (F+11) env
            (Circ.call "prepConst"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit (2^bits - N)] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt shGadgets [] (F+10) env
              (Circ.call "majChain" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
            (Circ.seq
              (FormalRV.QParam.elabAt shGadgets [] (F+9) env
                (Circ.CX (GExpr.lit (B + 2*bits)) (GExpr.lit FL)))
              (Circ.seq
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env
                  (Circ.call "majChainInv" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env
                  (Circ.call "prepConst"
                    [GExpr.lit bits, GExpr.lit B, GExpr.lit (2^bits - N)]
                    MapExpr.idM)))))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _ (hpc (F+3))
    (toBaseCom_seq [] venv 0 _ _ _ _ (majChain_lower_G dim bits B (F+2) env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _ (ccCX_lower dim B bits FL (F+8) env venv)
        (toBaseCom_seq [] venv 0 _ _ _ _ (majChainInv_lower_G dim bits B F env venv)
          (hpc F))))

/-! ## the PINS -/

theorem compareConst_binders : shCompareConstReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))] := rfl

theorem compareConst_assumes : shCompareConstReq.assumes
    = some { ket := Ket.w caAssumesW } := rfl

abbrev ccEnsuresW : Writer :=
  (((Writer.ketConst false (Band.one Space.q (.var "base"))).tensor
      (Writer.ketE (.var "u") caOdd)).tensor
    (Writer.ketConst false caEven)).tensor
    (Writer.ketE (SExpr.xor (.var "f") (SExpr.app "cmpGE" [.var "u", .var "N"]))
      (Band.one Space.q (.var "flag")))

theorem compareConst_ensures : shCompareConstReq.ensures
    = some { ket := Ket.w ccEnsuresW } := rfl

/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem compareConst_correct (F : Nat) (c : Ctx) (dim bits B N FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple shCompareConstReq shDefs (F+1) c dim
      (Com.useq (gateCom dim (ccPrep bits B N))
        (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
          (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
            (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
              (gateCom dim (ccPrep bits B N)))))) := by
  have hPw : gWithin B (B + 2*bits + 1) (ccPrep bits B N) :=
    prepareConstRead_within B (B + 2*bits + 1) B (2^bits - N) bits (le_refl B) (by omega)
  have hMw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  have hMIw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  have hPwt : Gate.WellTyped dim (ccPrep bits B N) :=
    cuccaro_prepareConstRead_wellTyped bits B (2^bits - N) dim (by omega)
  have hMwt : Gate.WellTyped dim (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_wellTyped bits B dim (by omega)
  have hMIwt : Gate.WellTyped dim (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_wellTyped bits B dim (by omega)
  refine specTriple_of_basis_relabel shCompareConstReq shDefs (F+1) c dim _ _ _
    (fun c' => Gate.applyNat (ccPrep bits B N)
        (Gate.applyNat (cuccaro_maj_chain_inv bits B)
          (ccAct B bits FL
            (Gate.applyNat (cuccaro_maj_chain bits B)
              (Gate.applyNat (ccPrep bits B N)
                (basisOf shDefs (F+1) c' caAssumesW (fun _ => false)))))))
    compareConst_assumes compareConst_ensures rfl rfl ?_
  rw [compareConst_binders]
  intro ju hju jf hjf
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hccx
  have hb : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "base") = (B : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "bits") = (bits : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hNe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "N") = (N : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  have hFLe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "flag") = (FL : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc)
  have hu : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hfv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "f") = ((jf : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < 2^bits := by
    rw [valN_toN (valN_pow shDefs (F+1) c _ _ 2 bits (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hnc))] at hju
    exact hju
  have hs0 := condAdd_basisOf (F+1) cc B bits FL ju jf (hb _) (hn _) (hu _) (hfv _) (hFLe _) hjuN
  -- the four steps
  have hcx : ccAct B bits FL
      (update (Gate.applyNat (cuccaro_compareConstForwardGate bits B N)
        (cuccaro_input_F B false 0 ju)) FL (Nat.testBit jf 0))
      = update (Gate.applyNat (cuccaro_compareConstForwardGate bits B N)
          (cuccaro_input_F B false 0 ju)) FL
          (xor (Nat.testBit jf 0) (decide (N ≤ ju))) := by
    unfold ccAct
    rw [update_eq, update_neq _ _ _ _ (show B + 2*bits ≠ FL by omega),
        cuccaro_compareConstForward_top_carry bits B N ju hN0 hNb hjuN, update_update]
  have hchain : Gate.applyNat (ccPrep bits B N)
        (Gate.applyNat (cuccaro_maj_chain_inv bits B)
          (ccAct B bits FL
            (Gate.applyNat (cuccaro_maj_chain bits B)
              (Gate.applyNat (ccPrep bits B N)
                (update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0))))))
      = update (cuccaro_input_F B false 0 ju) FL
          (xor (Nat.testBit jf 0) (decide (N ≤ ju))) := by
    rw [applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFLout,
        applyNat_update_out B (B + 2*bits + 1) _ hMw _ FL _ hFLout]
    rw [show Gate.applyNat (cuccaro_maj_chain bits B)
              (Gate.applyNat (ccPrep bits B N) (cuccaro_input_F B false 0 ju))
            = Gate.applyNat (cuccaro_compareConstForwardGate bits B N)
                (cuccaro_input_F B false 0 ju) from rfl]
    rw [hcx, applyNat_update_out B (B + 2*bits + 1) _ hMIw _ FL _ hFLout]
    rw [show Gate.applyNat (cuccaro_maj_chain_inv bits B)
              (Gate.applyNat (cuccaro_compareConstForwardGate bits B N)
                (cuccaro_input_F B false 0 ju))
            = Gate.applyNat (ccPrep bits B N) (cuccaro_input_F B false 0 ju) from
          cuccaro_maj_chain_inv_after_chain_eq_id bits B _]
    rw [applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFLout,
        prepareConstRead_involutive]
  have hV : toN (SExpr.evalF shDefs (F+1) cc
      (SExpr.xor (.var "f") (SExpr.app "cmpGE" [.var "u", .var "N"])))
      = Nat.xor jf (cmpGEN ju N) :=
    valN_toN (valN_xor _ _ _ _ _ jf (cmpGEN ju N) (hfv _)
      (sh_cmpGE_value F cc _ _ ju N (hu _) (hNe _)))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carry shDefs (F+1) cc B (hb _),
               wires_one_q shDefs (F+1) cc _ FL (hFLe _),
               wires_ca_odd shDefs (F+1) cc B bits (hb _) (hn _),
               wires_pc shDefs (F+1) cc B bits (hb _) (hn _),
               hV, valN_toN (hu _), List.mem_append] at hp
    simp only [hs0, hchain]
    rcases hp with ((hp | hp) | hp) | hp
    · -- the CARRY wire
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [update_neq _ _ _ _ (show B ≠ FL by omega)]
        exact cuccaro_input_F_at_c_in B false 0 ju⟩
    · -- the INPUT band, untouched
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 1 ≠ FL by omega)]
      exact cuccaro_input_F_at_b B q.2 false 0 ju
    · -- the WORKSPACE band, restored to zero
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 2 ≠ FL by omega),
          cuccaro_input_F_at_a B q.2 false 0 ju]
      simp
    · -- the FLAG — the whole point of the gadget
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hfd, ?_⟩
      rw [update_eq]
      show (Nat.testBit jf 0 ^^ decide (N ≤ ju)) = Nat.testBit (jf ^^^ cmpGEN ju N) 0
      rw [Nat.testBit_xor, testBit_cmpGEN]
  · -- the CHANNEL: §13, four times
    simp only [hs0]
    exact c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hPwt)
      (fun g => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMwt)
        (fun h => c_eval_useq_basis _ _ _ _
          (fun k => ccCX_basis dim B bits FL (by omega) hfd (by omega) k)
          (fun k => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMIwt)
            (c_eval_gateCom _ hPwt) k) h) g) _

theorem compareConst_meets_its_spec (F : Nat) (c : Ctx) (dim bits B N FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (hNb : N ≤ 2^bits)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+13) env
            (Circ.call "compareConst"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCompareConstReq shDefs (F+1) c dim Cm := by
  rw [compareConst_lower_G] at hC2
  cases hC2
  exact compareConst_correct F c dim bits B N FL hnc hbc hNc hfc hN0 hNb hFLout hdim hfd

theorem compareConst_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ)) (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shCompareConstReq shDefs (F+1) c 6
      (Com.useq (gateCom 6 (ccPrep 2 0 3))
        (Com.useq (gateCom 6 (cuccaro_maj_chain 2 0))
          (Com.useq (Com.embedU (BaseUCom.CNOT (0 + 2*2) 5))
            (Com.useq (gateCom 6 (cuccaro_maj_chain_inv 2 0))
              (gateCom 6 (ccPrep 2 0 3)))))) :=
  compareConst_meets_its_spec F c 6 2 0 3 5 hnc hbc hNc hfc (by omega) (by norm_num)
    (Or.inr (by omega)) (by omega) (by omega) 0 [] [] _ (compareConst_lower_G 6 2 0 3 5 0 [] [])


/-! ## §N.16 ★★★★★★ **`ctrlCompare`** — `compareConst` with the prepare CONTROLLED

```
gadget ctrlCompare[q: base + 2*bits + 1](bits, base, cst, ctrl, flag):
  prepMasked(bits, base, 2^(bits)-cst, ctrl) @ id()
  majChain(bits, base) @ id()
  CX(base+2*bits, flag)
  majChainInv(bits, base) @ id()
  prepMasked(bits, base, 2^(bits)-cst, ctrl) @ id()
```

★★ **THE ROW NEEDS NO CASE SPLIT ON THE CONTROL** — which is the point worth keeping.  The naive
reading is "if `d = 1` compare against `cst`, else do nothing", i.e. two different circuits and two
proofs.  Instead, `pmF_eq_prep` says the controlled prepare IS the UNcontrolled
`cuccaro_prepareConstRead` at a control-DEPENDENT constant:

    pmF B C ctrl bits g = Gate.applyNat (cuccaro_prepareConstRead bits B (if g ctrl then C else 0)) g

and `(if d then 2^bits - cst else 0) = 2^bits - tcNeff`, where `tcNeff = if d then cst else 2^bits`.
So the SAME prior theorem (`cuccaro_compareConstForward_top_carry`) applies to both branches, and
the `d = 0` case comes out as "compare against `2^bits`", which every `u < 2^bits` fails — exactly
the intended no-op.  The only case split left is the two-line `tcNeff_bit`.

⚠ `cuccaro_prepareConstRead bits B 0` is a wall of `cond false`, i.e. the identity, so the `d = 0`
instance is not a degenerate abuse of the lemma — it is the same gate.

★ TWO off-block wires now ride through the block (`ctrl` AND `flag`), so §12d's
`applyNat_update_out` is applied EIGHT times — twice per within-block gate.  `update_comm` is what
lets the two updates be reordered so `update_update` can collapse the flag write. -/

/-! ## ★★★★★★ `prepMasked`'s fold IS `prepareConstRead` at a CONTROL-DEPENDENT constant -/

theorem pmF_eq_prep (B C CT bits : Nat) (g : BasisFn)
    (hCT : ∀ i, i < bits → CT ≠ B + 2*i + 2) :
    pmF B C CT bits g
      = Gate.applyNat (cuccaro_prepareConstRead bits B (if g CT then C else 0)) g := by
  funext q
  by_cases hq : ∃ j, j < bits ∧ q = B + 2*j + 2
  · obtain ⟨j, hj, rfl⟩ := hq
    rw [pmF_at B C CT bits g j hj hCT,
        cuccaro_prepareConstRead_at_read bits B _ j hj]
    by_cases hg : g CT
    · rw [if_pos hg, hg]; simp
    · simp only [Bool.not_eq_true] at hg
      rw [hg, if_neg (by simp)]
      simp
  · push_neg at hq
    rw [pmF_off B C CT bits g q (fun i hi => hq i hi),
        cuccaro_prepareConstRead_at_other bits B _ q (fun i hi => (hq i hi).symm ∘ Eq.symm)]


/-! ## the EFFECTIVE comparison constant — the control turns the comparison on or off -/

/-- ★★★★★ `d = 1` compares against `cst`; `d = 0` compares against `2^bits`, which every `u` in
    range fails.  ONE expression covers both, so the row needs no case split until the very end. -/
abbrev tcNeff (C bits jd : Nat) : Nat := if Nat.testBit jd 0 then C else 2^bits

theorem tcNeff_pos (C bits jd : Nat) (hC0 : 0 < C) : 0 < tcNeff C bits jd := by
  unfold tcNeff
  by_cases h : Nat.testBit jd 0
  · rw [if_pos h]; exact hC0
  · rw [if_neg h]; exact Nat.two_pow_pos bits

theorem tcNeff_le (C bits jd : Nat) (hCb : C ≤ 2^bits) : tcNeff C bits jd ≤ 2^bits := by
  unfold tcNeff
  by_cases h : Nat.testBit jd 0
  · rw [if_pos h]; exact hCb
  · rw [if_neg h]

theorem tcNeff_sel (C bits jd : Nat) :
    (if Nat.testBit jd 0 then 2^bits - C else 0) = 2^bits - tcNeff C bits jd := by
  unfold tcNeff
  by_cases h : Nat.testBit jd 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; omega

theorem tcNeff_bit (C bits jd ju : Nat) (hjd : jd < 2) (hju : ju < 2^bits) :
    Nat.testBit (jd * cmpGEN ju C) 0 = decide (tcNeff C bits jd ≤ ju) := by
  unfold tcNeff
  interval_cases jd
  · rw [show Nat.testBit 0 0 = false from rfl, if_neg (by simp)]
    simp only [Nat.zero_mul]
    rw [show Nat.testBit 0 0 = false from rfl, eq_comm, decide_eq_false_iff_not]
    omega
  · rw [show Nat.testBit 1 0 = true from rfl, if_pos (by simp), Nat.one_mul, testBit_cmpGEN]

/-! ## the PINS -/

abbrev tcCtrl : Writer := Writer.ketE (.var "d") (Band.one Space.q (.var "ctrl"))

abbrev tcAssumesW : Writer := caAssumesW.tensor tcCtrl

abbrev tcEnsuresW : Writer :=
  ((((Writer.ketConst false (Band.one Space.q (.var "base"))).tensor
      (Writer.ketE (.var "u") caOdd)).tensor
    (Writer.ketConst false caEven)).tensor
    (Writer.ketE
      (SExpr.xor (.var "f") (SExpr.mul (.var "d") (SExpr.app "cmpGE" [.var "u", .var "cst"])))
      (Band.one Space.q (.var "flag")))).tensor tcCtrl

theorem ctrlCompare_binders : shCtrlCompareReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2)),
       ("d", some (SExpr.lit 2))] := rfl

theorem ctrlCompare_assumes : shCtrlCompareReq.assumes
    = some { ket := Ket.w tcAssumesW } := rfl

theorem ctrlCompare_ensures : shCtrlCompareReq.ensures
    = some { ket := Ket.w tcEnsuresW } := rfl

/-! ## the LOWERING -/

theorem ctrlCompare_lower_G (dim bits B C CT FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+13) env
        (Circ.call "ctrlCompare"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (caPM dim B (2^bits - C) CT bits)
          (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
            (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
              (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
                (caPM dim B (2^bits - C) CT bits))))) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt shGadgets [] (F+11) env
            (Circ.call "prepMasked"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit (2^bits - C), GExpr.lit CT] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt shGadgets [] (F+10) env
              (Circ.call "majChain" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
            (Circ.seq
              (FormalRV.QParam.elabAt shGadgets [] (F+9) env
                (Circ.CX (GExpr.lit (B + 2*bits)) (GExpr.lit FL)))
              (Circ.seq
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env
                  (Circ.call "majChainInv" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env
                  (Circ.call "prepMasked"
                    [GExpr.lit bits, GExpr.lit B, GExpr.lit (2^bits - C), GExpr.lit CT]
                    MapExpr.idM)))))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (prepMasked_lower_G dim bits B (2^bits - C) CT (F+3) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _ (majChain_lower_G dim bits B (F+2) env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _ (ccCX_lower dim B bits FL (F+8) env venv)
        (toBaseCom_seq [] venv 0 _ _ _ _ (majChainInv_lower_G dim bits B F env venv)
          (prepMasked_lower_G dim bits B (2^bits - C) CT F env venv))))

/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem ctrlCompare_correct (F : Nat) (c : Ctx) (dim bits B C CT FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hCc : c.lookupVar "cst" = (C : ℂ)) (hctc : c.lookupVar "ctrl" = (CT : ℂ))
    (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hC0 : 0 < C) (hCb : C ≤ 2^bits)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim) :
    specTriple shCtrlCompareReq shDefs (F+1) c dim
      (Com.useq (caPM dim B (2^bits - C) CT bits)
        (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
          (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
            (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
              (caPM dim B (2^bits - C) CT bits))))) := by
  have hCTb : ∀ i, i < bits → CT ≠ B + 2*i + 2 := fun i hi => by omega
  have hMw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  have hMIw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  have hMwt : Gate.WellTyped dim (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_wellTyped bits B dim (by omega)
  have hMIwt : Gate.WellTyped dim (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_wellTyped bits B dim (by omega)
  have hpm : ∀ f, c_eval (caPM dim B (2^bits - C) CT bits) (pureOf dim f)
      = pureOf dim (pmF B (2^bits - C) CT bits f) := fun f =>
    c_eval_loop_basis (dim := dim) (pmCell dim 0 B (2^bits - C) CT) (pmAct B (2^bits - C) CT)
      (List.range bits)
      (fun k hk g => pmCell_basis dim B (2^bits - C) CT k
        (by have := List.mem_range.mp hk; omega) hctd
        (by have := hCTb k (List.mem_range.mp hk); omega) g) f
  refine specTriple_of_basis_relabel shCtrlCompareReq shDefs (F+1) c dim _ _ _
    (fun c' => pmF B (2^bits - C) CT bits
        (Gate.applyNat (cuccaro_maj_chain_inv bits B)
          (ccAct B bits FL
            (Gate.applyNat (cuccaro_maj_chain bits B)
              (pmF B (2^bits - C) CT bits
                (basisOf shDefs (F+1) c' tcAssumesW (fun _ => false)))))))
    ctrlCompare_assumes ctrlCompare_ensures rfl rfl ?_
  rw [ctrlCompare_binders]
  intro ju hju jf hjf jd hjd
  set cc := ((c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ)).withVar "d"
    ((jd : Nat) : ℂ) with hccx
  have hb : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "base") = (B : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "bits") = (bits : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hCe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "cst") = (C : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hCc)
  have hCTe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "ctrl") = (CT : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hctc)
  have hFLe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "flag") = (FL : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc)
  have hu : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hfv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "f") = ((jf : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hdv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "d") = ((jd : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < 2^bits := by
    rw [valN_toN (valN_pow shDefs (F+1) c _ _ 2 bits (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hnc))] at hju
    exact hju
  have hjd2 : jd < 2 := by
    simpa [valN_toN (valN_lit shDefs (F+1)
      ((c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ)) 2)] using hjd
  -- the ASSUMES state: `condAdd`'s, with the CONTROL written on top
  have hs0 : basisOf shDefs (F+1) cc tcAssumesW (fun _ => false)
      = update (update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0)) CT
          (Nat.testBit jd 0) := by
    show writeBits (Band.wires shDefs (F+1) cc (Band.one Space.q (.var "ctrl")))
          (toN (SExpr.evalF shDefs (F+1) cc (SExpr.var "d")))
          (basisOf shDefs (F+1) cc caAssumesW (fun _ => false)) = _
    rw [wires_one_q shDefs (F+1) cc _ CT (hCTe _), valN_toN (hdv _), writeBits_one,
        condAdd_basisOf (F+1) cc B bits FL ju jf (hb _) (hn _) (hu _) (hfv _) (hFLe _) hjuN]
  have hNeff0 : 0 < tcNeff C bits jd := tcNeff_pos C bits jd hC0
  have hNeffb : tcNeff C bits jd ≤ 2^bits := tcNeff_le C bits jd hCb
  have hPw : gWithin B (B + 2*bits + 1)
      (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd)) :=
    prepareConstRead_within B (B + 2*bits + 1) B (2^bits - tcNeff C bits jd) bits
      (le_refl B) (by omega)
  -- STEP 1 — the controlled prepare IS `prepareConstRead` at the effective constant
  have h1 : pmF B (2^bits - C) CT bits
        (update (update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0)) CT
          (Nat.testBit jd 0))
      = update (update (Gate.applyNat
          (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL (Nat.testBit jf 0)) CT (Nat.testBit jd 0) := by
    rw [pmF_eq_prep B (2^bits - C) CT bits _ hCTb, update_eq, tcNeff_sel,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ CT _ hCTout,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFLout]
  -- STEP 2 — the MAJ chain completes the prior design's FORWARD COMPARATOR
  have h2 : Gate.applyNat (cuccaro_maj_chain bits B)
        (update (update (Gate.applyNat
          (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL (Nat.testBit jf 0)) CT (Nat.testBit jd 0))
      = update (update (Gate.applyNat
          (cuccaro_compareConstForwardGate bits B (tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL (Nat.testBit jf 0)) CT (Nat.testBit jd 0) := by
    rw [applyNat_update_out B (B + 2*bits + 1) _ hMw _ CT _ hCTout,
        applyNat_update_out B (B + 2*bits + 1) _ hMw _ FL _ hFLout]
    rfl
  -- STEP 3 — the CX reads the top carry onto the flag
  have h3 : ccAct B bits FL
        (update (update (Gate.applyNat
          (cuccaro_compareConstForwardGate bits B (tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL (Nat.testBit jf 0)) CT (Nat.testBit jd 0))
      = update (update (Gate.applyNat
          (cuccaro_compareConstForwardGate bits B (tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0) := by
    unfold ccAct
    rw [update_neq _ _ _ _ hne.symm, update_eq,
        update_neq _ _ _ _ (show B + 2*bits ≠ CT by omega),
        update_neq _ _ _ _ (show B + 2*bits ≠ FL by omega),
        cuccaro_compareConstForward_top_carry bits B (tcNeff C bits jd) ju hNeff0 hNeffb hjuN,
        FormalRV.Framework.update_comm _ CT FL _ _ hne, update_update]
  -- STEP 4 — the inverse MAJ chain undoes STEP 2, THROUGH the flag write
  have h4 : Gate.applyNat (cuccaro_maj_chain_inv bits B)
        (update (update (Gate.applyNat
          (cuccaro_compareConstForwardGate bits B (tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0))
      = update (update (Gate.applyNat
          (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0) := by
    rw [show Gate.applyNat (cuccaro_compareConstForwardGate bits B (tcNeff C bits jd))
              (cuccaro_input_F B false 0 ju)
            = Gate.applyNat (cuccaro_maj_chain bits B)
                (Gate.applyNat (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd))
                  (cuccaro_input_F B false 0 ju)) from rfl,
        applyNat_update_out B (B + 2*bits + 1) _ hMIw _ CT _ hCTout,
        applyNat_update_out B (B + 2*bits + 1) _ hMIw _ FL _ hFLout,
        cuccaro_maj_chain_inv_after_chain_eq_id bits B _]
  -- STEP 5 — the second controlled prepare undoes STEP 1
  have h5 : pmF B (2^bits - C) CT bits
        (update (update (Gate.applyNat
          (cuccaro_prepareConstRead bits B (2^bits - tcNeff C bits jd))
          (cuccaro_input_F B false 0 ju)) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0))
      = update (update (cuccaro_input_F B false 0 ju) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0) := by
    rw [pmF_eq_prep B (2^bits - C) CT bits _ hCTb, update_eq, tcNeff_sel,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ CT _ hCTout,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFLout,
        prepareConstRead_involutive]
  have hchain : pmF B (2^bits - C) CT bits
        (Gate.applyNat (cuccaro_maj_chain_inv bits B)
          (ccAct B bits FL
            (Gate.applyNat (cuccaro_maj_chain bits B)
              (pmF B (2^bits - C) CT bits
                (update (update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0)) CT
                  (Nat.testBit jd 0))))))
      = update (update (cuccaro_input_F B false 0 ju) FL
          (xor (Nat.testBit jf 0) (decide (tcNeff C bits jd ≤ ju)))) CT (Nat.testBit jd 0) := by
    rw [h1, h2, h3, h4, h5]
  have hVbit : Nat.testBit (jd * cmpGEN ju C) 0 = decide (tcNeff C bits jd ≤ ju) :=
    tcNeff_bit C bits jd ju hjd2 hjuN
  have hV : toN (SExpr.evalF shDefs (F+1) cc
      (SExpr.xor (.var "f") (SExpr.mul (.var "d") (SExpr.app "cmpGE" [.var "u", .var "cst"]))))
      = Nat.xor jf (jd * cmpGEN ju C) :=
    valN_toN (valN_xor _ _ _ _ _ jf (jd * cmpGEN ju C) (hfv _)
      (valN_mul _ _ _ _ _ jd (cmpGEN ju C) (hdv _)
        (sh_cmpGE_value F cc _ _ ju C (hu _) (hCe _))))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carry shDefs (F+1) cc B (hb _),
               wires_one_q shDefs (F+1) cc _ FL (hFLe _),
               wires_one_q shDefs (F+1) cc _ CT (hCTe _),
               wires_ca_odd shDefs (F+1) cc B bits (hb _) (hn _),
               wires_pc shDefs (F+1) cc B bits (hb _) (hn _),
               hV, valN_toN (hu _), valN_toN (hdv _), List.mem_append] at hp
    simp only [hs0, hchain]
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [update_neq _ _ _ _ (show B ≠ CT by omega),
            update_neq _ _ _ _ (show B ≠ FL by omega)]
        exact cuccaro_input_F_at_c_in B false 0 ju⟩
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 1 ≠ CT by omega),
          update_neq _ _ _ _ (show B + 2*q.2 + 1 ≠ FL by omega)]
      exact cuccaro_input_F_at_b B q.2 false 0 ju
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 2 ≠ CT by omega),
          update_neq _ _ _ _ (show B + 2*q.2 + 2 ≠ FL by omega),
          cuccaro_input_F_at_a B q.2 false 0 ju]
      simp
    · -- the FLAG
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hfd, ?_⟩
      rw [update_neq _ _ _ _ hne.symm, update_eq]
      show (Nat.testBit jf 0 ^^ decide (tcNeff C bits jd ≤ ju))
        = Nat.testBit (jf ^^^ (jd * cmpGEN ju C)) 0
      rw [Nat.testBit_xor, hVbit]
    · -- the CONTROL, untouched
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨hctd, by rw [update_eq]⟩
  · simp only [hs0]
    exact c_eval_useq_basis _ _ _ _ hpm
      (fun g => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMwt)
        (fun h => c_eval_useq_basis _ _ _ _
          (fun k => ccCX_basis dim B bits FL (by omega) hfd (by omega) k)
          (fun k => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMIwt) hpm k) h) g) _

theorem ctrlCompare_meets_its_spec (F : Nat) (c : Ctx) (dim bits B C CT FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hCc : c.lookupVar "cst" = (C : ℂ)) (hctc : c.lookupVar "ctrl" = (CT : ℂ))
    (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hC0 : 0 < C) (hCb : C ≤ 2^bits)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+13) env
            (Circ.call "ctrlCompare"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCtrlCompareReq shDefs (F+1) c dim Cm := by
  rw [ctrlCompare_lower_G] at hC2
  cases hC2
  exact ctrlCompare_correct F c dim bits B C CT FL hnc hbc hCc hctc hfc hC0 hCb
    hCTout hFLout hne hdim hctd hfd

theorem ctrlCompare_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hCc : c.lookupVar "cst" = ((3 : Nat) : ℂ)) (hctc : c.lookupVar "ctrl" = ((6 : Nat) : ℂ))
    (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shCtrlCompareReq shDefs (F+1) c 7
      (Com.useq (caPM 7 0 (2^2 - 3) 6 2)
        (Com.useq (gateCom 7 (cuccaro_maj_chain 2 0))
          (Com.useq (Com.embedU (BaseUCom.CNOT (0 + 2*2) 5))
            (Com.useq (gateCom 7 (cuccaro_maj_chain_inv 2 0))
              (caPM 7 0 (2^2 - 3) 6 2))))) :=
  ctrlCompare_meets_its_spec F c 7 2 0 3 6 5 hnc hbc hCc hctc hfc (by omega) (by norm_num)
    (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    0 [] [] _ (ctrlCompare_lower_G 7 2 0 3 6 5 0 [] [])


/-! ## §N.17 ★★★★★★ **`revRegSwap`** — and `rev` MEETS THE PRIOR DESIGN'S BIT-REVERSAL

```
gadget revRegSwap[q: oA + oB + n](n, oA, oB):
  for 0 ≤ r < n:
    qubitSwap(oA+r, oB+(n-1-r)) @ id()
```

★ The circuit half is §S's `swapFold` at `wa r = oA+r`, `wb r = oB+(n-1-r)`; the `requires`
(`0 < n`, and the two registers disjoint) is exactly `swapFold_at`'s hypothesis set.

★★ The VALUE half reuses `FormalRV/Arithmetic/BitReverseVal.lean`: `bitReverseVal_testBit` already
says bit `j` of the reversal is bit `n-1-j` of the input.  ⚠ But the two recursions DO NOT MATCH —
the corpus's `revBits` adds `bit(x,k) * 2^(w-1-k)` at a DESCENDING exponent while `funbool_to_nat`
DOUBLES and appends at the bottom.  They agree only up to a factor, and the bridge that makes the
induction go is

    revBitsN k n x = 2^(n-k) * funbool_to_nat k (fun j => x.testBit j)      (for k ≤ n)

— stating it WITHOUT the `2^(n-k)` fails at every step.  At `k = n` the factor is `1` and
`revN n x = bitReverseVal n x`, so `testBit_revN` is the prior lemma, unchanged.

⚠ The two bands are read at `oA + 1*j` (`strideWires _ 1 _`), and `1 * j` does NOT reduce to `j`
at a symbolic `j` — every band access needs an `omega`-backed `show`. -/

/-! ## §R the `rev` VALUE CHAIN -/

def revBitsN : Nat → Nat → Nat → Nat
  | 0,     _, _ => 0
  | k + 1, w, x => revBitsN k w x + (bitN x k) * 2^(w - 1 - k)

def revN (w x : Nat) : Nat := revBitsN w w x

/-- ★★★★★ the corpus's HIGH-first accumulator IS `funbool_to_nat`'s LOW-first one, scaled.
    ⚠ The two recursions differ: `revBits` adds `bit(x,k) * 2^(w-1-k)` at a DESCENDING exponent,
    `funbool_to_nat` doubles and appends at the bottom.  They agree only up to the factor
    `2^(w-k)`, and stating the bridge WITH that factor is what makes the induction go. -/
theorem revBitsN_eq_fb (n x : Nat) : ∀ k, k ≤ n →
    revBitsN k n x = 2^(n-k) * funbool_to_nat k (fun j => Nat.testBit x j) := by
  intro k
  induction k with
  | zero => intro _; simp [revBitsN]
  | succ m ih =>
      intro hm
      show revBitsN m n x + (bitN x m) * 2^(n - 1 - m) = _
      rw [ih (by omega), funbool_to_nat_succ]
      have he : n - m = (n - (m+1)) + 1 := by omega
      rw [he, pow_succ]
      unfold bitN
      have he2 : n - 1 - m = n - (m+1) := by omega
      rw [he2]
      by_cases hb : Nat.testBit x m
      · rw [if_pos hb]; ring
      · rw [if_neg hb]; ring

theorem revN_eq_bitReverseVal (n x : Nat) : revN n x = bitReverseVal n x := by
  unfold revN bitReverseVal
  rw [revBitsN_eq_fb n x n (le_refl n)]
  simp

theorem testBit_revN (n x j : Nat) (hj : j < n) :
    Nat.testBit (revN n x) j = Nat.testBit x (n - 1 - j) := by
  rw [revN_eq_bitReverseVal]
  exact bitReverseVal_testBit n x j hj

theorem sh_revBits_lookup : shDefs.find? (fun p => p.1 == "revBits")
    = some ("revBits",
        { params := ["k","w","x"],
          body :=
            SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
              (SExpr.add (SExpr.app "revBits" [SExpr.sub (.var "k") (.lit 1), .var "w", .var "x"])
                (SExpr.mul (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
                  (SExpr.pow (.lit 2)
                    (SExpr.sub (SExpr.sub (.var "w") (.lit 1))
                      (SExpr.sub (.var "k") (.lit 1)))))) }) := rfl

theorem sh_revBits_unfold (F : Nat) (c : Ctx) (K W X : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "revBits" [K, W, X])
      = SExpr.evalF shDefs F
          { c with vars := [("k", SExpr.evalF shDefs F c K),
                            ("w", SExpr.evalF shDefs F c W),
                            ("x", SExpr.evalF shDefs F c X)] ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
            (SExpr.add (SExpr.app "revBits" [SExpr.sub (.var "k") (.lit 1), .var "w", .var "x"])
              (SExpr.mul (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
                (SExpr.pow (.lit 2)
                  (SExpr.sub (SExpr.sub (.var "w") (.lit 1))
                    (SExpr.sub (.var "k") (.lit 1))))))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [sh_revBits_lookup]
  rfl

set_option maxHeartbeats 1000000 in
theorem sh_revBits_value (w x : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke We Xe : SExpr), k ≤ w →
      (∀ f, SExpr.evalF shDefs f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c We = (w : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Xe = (x : ℂ)) →
      SExpr.evalF shDefs (F + (k+1)) c (SExpr.app "revBits" [Ke, We, Xe])
        = ((revBitsN k w x : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke We Xe _ hK _ _
      have hf : F + (0+1) = F + 1 := by omega
      rw [hf, sh_revBits_unfold F c Ke We Xe, hK F]
      refine valN_iteCmp_eq shDefs F _ _ _ _ _ 0 0 (revBitsN 0 w x)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact valN_lit _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke We Xe hkw hK hW hX
      have hf : F + (K+1+1) = (F + (K+1)) + 1 := by omega
      rw [hf, sh_revBits_unfold (F + (K+1)) c Ke We Xe, hK (F+(K+1)), hW (F+(K+1)),
          hX (F+(K+1))]
      set c' : Ctx := { c with vars := [("k", ((K+1:Nat):ℂ)), ("w", (w:ℂ)), ("x", (x:ℂ))]
                              ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "k") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvw : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "w") = ((w:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF shDefs f c' (SExpr.sub (.var "k") (.lit 1)) = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub shDefs f c' (.var "k") (.lit 1) (K+1) 1 (hvk f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hwpred : ∀ f, SExpr.evalF shDefs f c' (SExpr.sub (.var "w") (.lit 1))
          = ((w-1:Nat):ℂ) :=
        fun f => valN_sub shDefs f c' (.var "w") (.lit 1) w 1 (hvw f)
          (valN_lit _ _ _ _) (by omega)
      have hexp : ∀ f, SExpr.evalF shDefs f c'
          (SExpr.sub (SExpr.sub (.var "w") (.lit 1)) (SExpr.sub (.var "k") (.lit 1)))
          = ((w - 1 - K : Nat) : ℂ) :=
        fun f => valN_sub shDefs f c' _ _ (w-1) K (hwpred f) (hpred f) (by omega)
      have hrec : SExpr.evalF shDefs (F + (K+1)) c'
          (SExpr.app "revBits" [SExpr.sub (.var "k") (.lit 1), .var "w", .var "x"])
          = ((revBitsN K w x : Nat) : ℂ) := ih F c' _ _ _ (by omega) hpred hvw hvx
      have hbx : SExpr.evalF shDefs (F + (K+1)) c'
          (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN x K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact sh_bit_value (F+K) c' _ _ x K (hvx _) (hpred _)
      refine valN_iteCmp_eq shDefs (F+(K+1)) c' _ _ _ _ (K+1) 0 (revBitsN (K+1) w x)
        (hvk _) (valN_lit _ _ _ _) (fun h => absurd h (by omega)) ?_
      intro _
      show SExpr.evalF shDefs (F+(K+1)) c' (SExpr.add _ _) = _
      exact valN_add _ _ _ _ _ (revBitsN K w x) (bitN x K * 2^(w-1-K)) hrec
        (valN_mul _ _ _ _ _ (bitN x K) (2^(w-1-K)) hbx
          (valN_pow _ _ _ _ _ 2 (w-1-K) (valN_lit _ _ _ _) (hexp _)))

theorem sh_rev_lookup : shDefs.find? (fun p => p.1 == "rev")
    = some ("rev", { params := ["w","x"],
                     body := SExpr.app "revBits" [.var "w", .var "w", .var "x"] }) := rfl

theorem sh_rev_unfold (F : Nat) (c : Ctx) (W X : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "rev" [W, X])
      = SExpr.evalF shDefs F
          { c with vars := [("w", SExpr.evalF shDefs F c W),
                            ("x", SExpr.evalF shDefs F c X)] ++ c.vars }
          (SExpr.app "revBits" [.var "w", .var "w", .var "x"]) := by
  conv_lhs => rw [SExpr.evalF]
  rw [sh_rev_lookup]
  rfl

theorem sh_rev_value (F : Nat) (c : Ctx) (W X : SExpr) (w x : Nat)
    (hW : SExpr.evalF shDefs (F + (w+1)) c W = (w : ℂ))
    (hX : SExpr.evalF shDefs (F + (w+1)) c X = (x : ℂ)) :
    SExpr.evalF shDefs (F + (w+2)) c (SExpr.app "rev" [W, X])
      = ((revN w x : Nat) : ℂ) := by
  have hf : F + (w+2) = (F + (w+1)) + 1 := by omega
  rw [hf, sh_rev_unfold (F + (w+1)) c W X, hW, hX]
  exact sh_revBits_value w x w F _ _ _ _ (le_refl w)
    (fun f => valN_var _ _ _ _ _ rfl) (fun f => valN_var _ _ _ _ _ rfl)
    (fun f => valN_var _ _ _ _ _ rfl)


/-! ## the LOWERING -/

noncomputable abbrev swapCom (dim A B : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT A B))
    (Com.useq (Com.embedU (BaseUCom.CNOT B A)) (Com.embedU (BaseUCom.CNOT A B)))

theorem qubitSwap_lower_G (dim A B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "qubitSwap" [GExpr.lit A, GExpr.lit B] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (swapCom dim A B) := by
  show some (Com.useq (Com.embedU (BaseUCom.CNOT (0+A) (0+B)))
             (Com.useq (Com.embedU (BaseUCom.CNOT (0+B) (0+A)))
               (Com.embedU (BaseUCom.CNOT (0+A) (0+B))))) = _
  simp only [Nat.zero_add]

theorem revRegSwap_lower_G (dim n oA oB F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+10) env
        (Circ.call "revRegSwap" [GExpr.lit n, GExpr.lit oA, GExpr.lit oB]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
          (fun acc r => Com.useq acc (swapCom dim (oA + r) (oB + (n-1-r)))) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun r => FormalRV.QParam.elabAt shGadgets [] (F+8) (("r", 0+r) :: env)
            (Circ.call "qubitSwap"
              [GExpr.lit (oA + (0+r)), GExpr.lit (oB + (n-1-(0+r)))] MapExpr.idM))
          n).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun r => by simpa using qubitSwap_lower_G dim (oA + (0+r)) (oB + (n-1-(0+r))) F _ venv) n

/-! ## the PINS -/

abbrev rrA : Band := Band.range Space.q (.var "oA") (SExpr.add (.var "oA") (.var "n"))
abbrev rrB : Band := Band.range Space.q (.var "oB") (SExpr.add (.var "oB") (.var "n"))

theorem revRegSwap_binders : shRevRegSwapReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "n"))),
       ("v", some (SExpr.pow (.lit 2) (.var "n")))] := rfl

abbrev rsAssumesW (loA hiA loB hiB : SExpr) : Writer :=
  (Writer.ketE (.var "u") (Band.range Space.q loA hiA)).tensor
    (Writer.ketE (.var "v") (Band.range Space.q loB hiB))

abbrev rsEnsuresW (loA hiA loB hiB We : SExpr) : Writer :=
  (Writer.ketE (SExpr.app "rev" [We, .var "v"]) (Band.range Space.q loA hiA)).tensor
    (Writer.ketE (SExpr.app "rev" [We, .var "u"]) (Band.range Space.q loB hiB))

theorem revRegSwap_assumes : shRevRegSwapReq.assumes
    = some { ket := Ket.w (rsAssumesW (.var "oA") (SExpr.add (.var "oA") (.var "n"))
        (.var "oB") (SExpr.add (.var "oB") (.var "n"))) } := rfl

theorem revRegSwap_ensures : shRevRegSwapReq.ensures
    = some { ket := Ket.w (rsEnsuresW (.var "oA") (SExpr.add (.var "oA") (.var "n"))
        (.var "oB") (SExpr.add (.var "oB") (.var "n")) (.var "n")) } := rfl

/-- ★★★★ a CONTIGUOUS band, at any two endpoint expressions. -/
theorem wires_range2 (de : DefEnv) (F : Nat) (c : Ctx) (lo hi : SExpr) (o n : Nat)
    (hlo : SExpr.evalF de F c lo = (o : ℂ))
    (hhi : SExpr.evalF de F c hi = ((o + n : Nat) : ℂ)) :
    Band.wires de F c (Band.range Space.q lo hi) = strideWires o 1 n := by
  rw [wires_range_q de F c lo hi o (o+n) hlo hhi]
  congr 1
  omega

/-! ### ★★★★★★ THE REVERSING-SWAP SHAPE, stated once for every block that has it

⚠ `encodeAdapter` is `revRegSwap` at CONCRETE offsets: same two `Band.range` writers holding
`u`/`v` and then `rev(w,v)`/`rev(w,u)`, but with `q[0,bits)` and `q[3*bits+3, 4*bits+3)` in place of
`q[oA,oA+n)`.  Opening the four endpoint expressions AND the width expression turns the second row
into an instance — the same move that made `condSub` free.

⚠ `We` occurs in the `rev` calls only; the binder bounds `u,v < 2^We` are NEVER USED, because a
swap does not care how large the values are — it moves whole wires.  So the shape needs no
hypothesis about them, which is why one `hWe` at the fully-extended context suffices. -/
set_option maxHeartbeats 4000000 in
theorem revSwap_shape_correct (b : SpecBlock) (loA hiA loB hiB We : SExpr)
    (F : Nat) (c : Ctx) (dim n oA oB : Nat)
    (hBin : b.binders = [("u", some (SExpr.pow (.lit 2) We)),
                         ("v", some (SExpr.pow (.lit 2) We))])
    (hA : b.assumes = some { ket := Ket.w (rsAssumesW loA hiA loB hiB) })
    (hE : b.ensures = some { ket := Ket.w (rsEnsuresW loA hiA loB hiB We) })
    (hloA : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) loA = (oA : ℂ))
    (hhiA : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) hiA = ((oA + n : Nat) : ℂ))
    (hloB : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) loB = (oB : ℂ))
    (hhiB : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) hiB = ((oB + n : Nat) : ℂ))
    (hWe : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) We = (n : ℂ))
    (hn0 : 0 < n) (hdisj : oA + n ≤ oB ∨ oB + n ≤ oA)
    (hdA : oA + n ≤ dim) (hdB : oB + n ≤ dim) :
    specTriple b shDefs (F + (n+2)) c dim
      ((List.range n).foldl
        (fun acc r => Com.useq acc (swapCom dim (oA + r) (oB + (n-1-r)))) Com.cskip) := by
  have hwaI : ∀ i j, i < n → j < n → oA + i = oA + j → i = j := by intro i j _ _ h; omega
  have hwbI : ∀ i j, i < n → j < n → oB + (n-1-i) = oB + (n-1-j) → i = j := by
    intro i j hi hj h; omega
  have hab : ∀ i j, i < n → j < n → oA + i ≠ oB + (n-1-j) := by intro i j hi hj; omega
  refine specTriple_of_basis_relabel b shDefs (F + (n+2)) c dim _ _ _
    (fun c' => swapFold (fun r => oA + r) (fun r => oB + (n-1-r)) n
        (basisOf shDefs (F + (n+2)) c' (rsAssumesW loA hiA loB hiB) (fun _ => false)))
    hA hE rfl rfl ?_
  rw [hBin]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hccx
  have hu : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hwA : Band.wires shDefs (F + (n+2)) cc (Band.range Space.q loA hiA)
      = strideWires oA 1 n :=
    wires_range2 shDefs _ cc loA hiA oA n (by rw [hccx]; exact hloA _ _ _)
      (by rw [hccx]; exact hhiA _ _ _)
  have hwB : Band.wires shDefs (F + (n+2)) cc (Band.range Space.q loB hiB)
      = strideWires oB 1 n :=
    wires_range2 shDefs _ cc loB hiB oB n (by rw [hccx]; exact hloB _ _ _)
      (by rw [hccx]; exact hhiB _ _ _)
  have hs0 : basisOf shDefs (F + (n+2)) cc (rsAssumesW loA hiA loB hiB) (fun _ => false)
      = writeBits (strideWires oB 1 n) jv
          (writeBits (strideWires oA 1 n) ju (fun _ => false)) := by
    show writeBits (Band.wires shDefs (F + (n+2)) cc (Band.range Space.q loB hiB))
          (toN (SExpr.evalF shDefs (F + (n+2)) cc (SExpr.var "v")))
          (writeBits (Band.wires shDefs (F + (n+2)) cc (Band.range Space.q loA hiA))
            (toN (SExpr.evalF shDefs (F + (n+2)) cc (SExpr.var "u"))) (fun _ => false)) = _
    rw [hwA, hwB, valN_toN (hu _), valN_toN (hv _)]
  have hA' : ∀ i, i < n →
      writeBits (strideWires oB 1 n) jv (writeBits (strideWires oA 1 n) ju (fun _ => false))
        (oA + i) = Nat.testBit ju i := by
    intro i hi
    rw [writeBits_stride_off oB 1 jv n _ (oA + i) (fun p hp => by omega),
        show oA + i = oA + 1*i by omega,
        writeBits_stride_at oA 1 ju (by omega) n _ i hi]
  have hB' : ∀ i, i < n →
      writeBits (strideWires oB 1 n) jv (writeBits (strideWires oA 1 n) ju (fun _ => false))
        (oB + i) = Nat.testBit jv i := by
    intro i hi
    rw [show oB + i = oB + 1*i by omega,
        writeBits_stride_at oB 1 jv (by omega) n _ i hi]
  have hVu : toN (SExpr.evalF shDefs (F + (n+2)) cc (SExpr.app "rev" [We, .var "u"]))
      = revN n ju :=
    valN_toN (sh_rev_value F cc _ _ n ju (by rw [hccx]; exact hWe _ _ _) (hu _))
  have hVv : toN (SExpr.evalF shDefs (F + (n+2)) cc (SExpr.app "rev" [We, .var "v"]))
      = revN n jv :=
    valN_toN (sh_rev_value F cc _ _ n jv (by rw [hccx]; exact hWe _ _ _) (hv _))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwA, hwB, hVu, hVv, List.mem_append, List.mem_map] at hp
    simp only [hs0]
    rcases hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem oA 1 n q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show oA + 1*q.2 = oA + q.2 by omega]
      rw [(swapFold_at (fun r => oA + r) (fun r => oB + (n-1-r)) _ n hwaI hwbI hab n
            (le_refl n) q.2 hlt).1, hB' (n-1-q.2) (by omega), testBit_revN n jv q.2 hlt]
    · obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem oB 1 n q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show oB + 1*q.2 = oB + (n-1-(n-1-q.2)) by omega]
      rw [(swapFold_at (fun r => oA + r) (fun r => oB + (n-1-r)) _ n hwaI hwbI hab n
            (le_refl n) (n-1-q.2) (by omega)).2, hA' (n-1-q.2) (by omega),
          testBit_revN n ju q.2 hlt]
  · simp only [hs0]
    exact c_eval_loop_basis (dim := dim)
      (fun r => swapCom dim (oA + r) (oB + (n-1-r)))
      (fun r => swapAct (oA + r) (oB + (n-1-r))) (List.range n)
      (fun r hr g => by
        have hrn := List.mem_range.mp hr
        exact swapCell_basis dim (oA + r) (oB + (n-1-r)) (by omega) (by omega)
          (hab r r hrn hrn) g) _

/-- ★ `revRegSwap` is the shape at its own four endpoint expressions. -/
theorem revRegSwap_correct (F : Nat) (c : Ctx) (dim n oA oB : Nat)
    (hnc : c.lookupVar "n" = (n : ℂ)) (hac : c.lookupVar "oA" = (oA : ℂ))
    (hbc : c.lookupVar "oB" = (oB : ℂ))
    (hn0 : 0 < n) (hdisj : oA + n ≤ oB ∨ oB + n ≤ oA)
    (hdA : oA + n ≤ dim) (hdB : oB + n ≤ dim) :
    specTriple shRevRegSwapReq shDefs (F + (n+2)) c dim
      ((List.range n).foldl
        (fun acc r => Com.useq acc (swapCom dim (oA + r) (oB + (n-1-r)))) Com.cskip) := by
  have hn : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) (SExpr.var "n") = (n : ℂ) :=
    fun g x y => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have ha : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) (SExpr.var "oA") = (oA : ℂ) :=
    fun g x y => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hac)
  have hb : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) (SExpr.var "oB") = (oB : ℂ) :=
    fun g x y => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  exact revSwap_shape_correct shRevRegSwapReq _ _ _ _ _ F c dim n oA oB
    revRegSwap_binders revRegSwap_assumes revRegSwap_ensures
    ha (fun g x y => valN_add _ _ _ _ _ oA n (ha g x y) (hn g x y)) hb
    (fun g x y => valN_add _ _ _ _ _ oB n (hb g x y) (hn g x y)) hn hn0 hdisj hdA hdB

theorem revRegSwap_meets_its_spec (F : Nat) (c : Ctx) (dim n oA oB : Nat)
    (hnc : c.lookupVar "n" = (n : ℂ)) (hac : c.lookupVar "oA" = (oA : ℂ))
    (hbc : c.lookupVar "oB" = (oB : ℂ))
    (hn0 : 0 < n) (hdisj : oA + n ≤ oB ∨ oB + n ≤ oA)
    (hdA : oA + n ≤ dim) (hdB : oB + n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+10) env
            (Circ.call "revRegSwap" [GExpr.lit n, GExpr.lit oA, GExpr.lit oB]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shRevRegSwapReq shDefs (F + (n+2)) c dim Cm := by
  rw [revRegSwap_lower_G] at hC2
  cases hC2
  exact revRegSwap_correct F c dim n oA oB hnc hac hbc hn0 hdisj hdA hdB

theorem revRegSwap_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hac : c.lookupVar "oA" = ((0 : Nat) : ℂ))
    (hbc : c.lookupVar "oB" = ((2 : Nat) : ℂ)) :
    specTriple shRevRegSwapReq shDefs (F + (2+2)) c 4
      ((List.range 2).foldl
        (fun acc r => Com.useq acc (swapCom 4 (0 + r) (2 + (2-1-r)))) Com.cskip) :=
  revRegSwap_meets_its_spec F c 4 2 0 2 hnc hac hbc (by omega) (Or.inl (by omega))
    (by omega) (by omega) 0 [] [] _ (revRegSwap_lower_G 4 2 0 2 0 [] [])


/-! ## §N.18 ★★★★★★ **`encodeAdapter`** — the SECOND instance of the reversing-swap shape

```
gadget encodeAdapter[q: 4*bits + 3](bits):
  revRegSwap(bits, 0, bits+(2+(2*bits+1)+0)) @ id()
```

★ No proof: `revSwap_shape_correct` at `(loA,hiA,loB,hiB,We) = (0, bits, 3*bits+3, 4*bits+3, bits)`.
Second time the SLOT-generalisation has paid for a whole row (after `condSub`).

⚠ The LOWERING will NOT go through by rewriting the offset first.  `elabAt` literalises the
argument by EVALUATING it, so `lit (bits + (2 + (2*bits+1) + 0))` and `lit (3*bits+3)` elaborate to
DIFFERENT terms at a symbolic `bits` — they are propositionally but not definitionally equal.
Rewrite the GOAL's right-hand side into the raw form and quote `revRegSwap_lower_G` unrewritten;
rewriting the pin instead breaks the defeq that makes the `exact` work. -/

theorem encodeAdapter_binders : shEncodeAdapterReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))),
       ("v", some (SExpr.pow (.lit 2) (.var "bits")))] := rfl

theorem encodeAdapter_assumes : shEncodeAdapterReq.assumes
    = some { ket := Ket.w (rsAssumesW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3))) } := rfl

theorem encodeAdapter_ensures : shEncodeAdapterReq.ensures
    = some { ket := Ket.w (rsEnsuresW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)) (.var "bits")) } := rfl

theorem encodeAdapter_lower_G (dim bits F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+11) env
        (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range bits).foldl
          (fun acc r => Com.useq acc (swapCom dim (0 + r) ((3*bits+3) + (bits-1-r))))
          Com.cskip) := by
  rw [show (3*bits+3) = bits + (2 + (2*bits+1) + 0) from by omega]
  exact revRegSwap_lower_G dim bits 0 (bits + (2 + (2*bits+1) + 0)) F env venv

set_option maxHeartbeats 4000000 in
theorem encodeAdapter_correct (F : Nat) (c : Ctx) (dim bits : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ))
    (hb0 : 0 < bits) (hdim : 4*bits + 3 ≤ dim) :
    specTriple shEncodeAdapterReq shDefs (F + (bits+2)) c dim
      ((List.range bits).foldl
        (fun acc r => Com.useq acc (swapCom dim (0 + r) ((3*bits+3) + (bits-1-r))))
        Com.cskip) := by
  have hbe : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) (SExpr.var "bits") = (bits : ℂ) :=
    fun g x y => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  exact revSwap_shape_correct shEncodeAdapterReq _ _ _ _ _ F c dim bits 0 (3*bits+3)
    encodeAdapter_binders encodeAdapter_assumes encodeAdapter_ensures
    (fun g x y => valN_lit _ _ _ _)
    (fun g x y => by rw [show 0 + bits = bits from by omega]; exact hbe g x y)
    (fun g x y => valN_add _ _ _ _ _ (3*bits) 3
      (valN_mul _ _ _ _ _ 3 bits (valN_lit _ _ _ _) (hbe g x y)) (valN_lit _ _ _ _))
    (fun g x y => by
      rw [show (3*bits+3) + bits = 4*bits + 3 from by omega]
      exact valN_add _ _ _ _ _ (4*bits) 3
        (valN_mul _ _ _ _ _ 4 bits (valN_lit _ _ _ _) (hbe g x y)) (valN_lit _ _ _ _))
    hbe hb0 (Or.inl (by omega)) (by omega) (by omega)

theorem encodeAdapter_meets_its_spec (F : Nat) (c : Ctx) (dim bits : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ))
    (hb0 : 0 < bits) (hdim : 4*bits + 3 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+11) env
            (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple shEncodeAdapterReq shDefs (F + (bits+2)) c dim Cm := by
  rw [encodeAdapter_lower_G] at hC2
  cases hC2
  exact encodeAdapter_correct F c dim bits hnc hb0 hdim

theorem encodeAdapter_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) :
    specTriple shEncodeAdapterReq shDefs (F + (2+2)) c 11
      ((List.range 2).foldl
        (fun acc r => Com.useq acc (swapCom 11 (0 + r) ((3*2+3) + (2-1-r)))) Com.cskip) :=
  encodeAdapter_meets_its_spec F c 11 2 hnc (by omega) (by omega) 0 [] [] _
    (encodeAdapter_lower_G 11 2 0 [] [])


/-! ## §N.19 ★★★★★★ **`swapAccMult`** — §S's fold at a STRIDED/CONTIGUOUS wire pair

```
gadget swapAccMult[q: 4*bits + 3](bits):
  for 0 ≤ s < bits:
    qubitSwap(2+2*s+1, 2+(2*bits+1)+s) @ id()
```

★ Third and last user of §S.  The point of stating `swapFold_at` over ARBITRARY maps is visible
here: `revRegSwap` pairs contiguous-with-reversed-contiguous, this one pairs a STRIDED odd band
with a CONTIGUOUS accumulator, and the fold lemma is quoted unchanged.  Injectivity and
disjointness are pure `omega` at these maps.

⚠ The `assumes` is a SIX-factor tensor and three of the factors are never touched — wires 0,1,2
and the whole EVEN band.  Those cost four `z`-reads, and the even band is disjoint from the swap
only because the swapped wires are ODD (`2+2s+1`); nothing in the `requires` says so, it is forced
by the wire ARITHMETIC.

⚠ Do NOT put `List.mem_map` in the outer `simp only … at hp`: it rewrites the three SINGLETON
bands' membership into an existential too, and the `subst` for those branches then fails.  Split
it per branch. -/

abbrev saA (s : Nat) : Nat := 2 + 2*s + 1
abbrev saB (bits s : Nat) : Nat := 2 + (2*bits + 1) + s

abbrev saOdd : Band :=
  Band.strided Space.q (.lit 3) (SExpr.add (SExpr.mul (.lit 2) (.var "bits")) (.lit 2)) (.lit 2)
abbrev saEven : Band :=
  Band.strided Space.q (.lit 4) (SExpr.add (SExpr.mul (.lit 2) (.var "bits")) (.lit 3)) (.lit 2)
abbrev saAcc : Band :=
  Band.range Space.q (SExpr.add (SExpr.mul (.lit 2) (.var "bits")) (.lit 3))
    (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))

abbrev saW (x y : SExpr) : Writer :=
  (((((Writer.ketConst false (Band.one Space.q (.lit 0))).tensor
        (Writer.ketConst false (Band.one Space.q (.lit 1)))).tensor
      (Writer.ketConst false (Band.one Space.q (.lit 2)))).tensor
    (Writer.ketE x saOdd)).tensor
    (Writer.ketConst false saEven)).tensor
    (Writer.ketE y saAcc)

theorem swapAccMult_binders : shSwapAccMultReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))),
       ("v", some (SExpr.pow (.lit 2) (.var "bits")))] := rfl

theorem swapAccMult_assumes : shSwapAccMultReq.assumes
    = some { ket := Ket.w (saW (.var "v") (.var "u")) } := rfl

theorem swapAccMult_ensures : shSwapAccMultReq.ensures
    = some { ket := Ket.w (saW (.var "u") (.var "v")) } := rfl

theorem wires_saOdd (F : Nat) (c : Ctx) (bits : Nat) (hb0 : 0 < bits)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires shDefs F c saOdd = strideWires 3 2 bits := by
  rw [wires_strided_q shDefs F c _ _ _ 3 (2*bits+2) 2 (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ (2*bits) 2 (valN_mul _ _ _ _ _ 2 bits (valN_lit _ _ _ _) hn)
          (valN_lit _ _ _ _)) (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_saEven (F : Nat) (c : Ctx) (bits : Nat) (hb0 : 0 < bits)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires shDefs F c saEven = strideWires 4 2 bits := by
  rw [wires_strided_q shDefs F c _ _ _ 4 (2*bits+3) 2 (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ (2*bits) 3 (valN_mul _ _ _ _ _ 2 bits (valN_lit _ _ _ _) hn)
          (valN_lit _ _ _ _)) (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_saAcc (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires shDefs F c saAcc = strideWires (2*bits+3) 1 bits :=
  wires_range2 shDefs F c _ _ (2*bits+3) bits
    (valN_add _ _ _ _ _ (2*bits) 3 (valN_mul _ _ _ _ _ 2 bits (valN_lit _ _ _ _) hn)
      (valN_lit _ _ _ _))
    (by rw [show 2*bits+3+bits = 3*bits+3 from by omega]
        exact valN_add _ _ _ _ _ (3*bits) 3
          (valN_mul _ _ _ _ _ 3 bits (valN_lit _ _ _ _) hn) (valN_lit _ _ _ _))

theorem swapAccMult_lower_G (dim bits F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+10) env
        (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range bits).foldl
          (fun acc s => Com.useq acc (swapCom dim (saA s) (saB bits s))) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun s => FormalRV.QParam.elabAt shGadgets [] (F+8) (("s", 0+s) :: env)
            (Circ.call "qubitSwap"
              [GExpr.lit (2 + 2*(0+s) + 1), GExpr.lit (2 + (2*bits+1) + (0+s))]
              MapExpr.idM)) bits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun s => by
      simpa using qubitSwap_lower_G dim (2 + 2*(0+s) + 1) (2 + (2*bits+1) + (0+s)) F _ venv) bits

set_option maxHeartbeats 4000000 in
theorem swapAccMult_correct (F : Nat) (c : Ctx) (dim bits : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ))
    (hb0 : 0 < bits) (hdim : 4*bits + 3 ≤ dim) :
    specTriple shSwapAccMultReq shDefs F c dim
      ((List.range bits).foldl
        (fun acc s => Com.useq acc (swapCom dim (saA s) (saB bits s))) Com.cskip) := by
  have hwaI : ∀ i j, i < bits → j < bits → saA i = saA j → i = j := by
    intro i j _ _ h; simp only [saA] at h; omega
  have hwbI : ∀ i j, i < bits → j < bits → saB bits i = saB bits j → i = j := by
    intro i j _ _ h; simp only [saB] at h; omega
  have hab : ∀ i j, i < bits → j < bits → saA i ≠ saB bits j := by
    intro i j hi hj; simp only [saA, saB]; omega
  refine specTriple_of_basis_relabel shSwapAccMultReq shDefs F c dim _ _ _
    (fun c' => swapFold saA (saB bits) bits
        (basisOf shDefs F c' (saW (.var "v") (.var "u")) (fun _ => false)))
    swapAccMult_assumes swapAccMult_ensures rfl rfl ?_
  rw [swapAccMult_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hccx
  have hn : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "bits") = (bits : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hu : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hw1 : Band.wires shDefs F cc (Band.one Space.q (.lit 0)) = [0] :=
    wires_one_q shDefs F cc _ 0 (valN_lit _ _ _ _)
  have hw2 : Band.wires shDefs F cc (Band.one Space.q (.lit 1)) = [1] :=
    wires_one_q shDefs F cc _ 1 (valN_lit _ _ _ _)
  have hw3 : Band.wires shDefs F cc (Band.one Space.q (.lit 2)) = [2] :=
    wires_one_q shDefs F cc _ 2 (valN_lit _ _ _ _)
  have hwO := wires_saOdd F cc bits hb0 (hn _)
  have hwE := wires_saEven F cc bits hb0 (hn _)
  have hwA := wires_saAcc F cc bits (hn _)
  -- the ASSUMES state, named
  set z : BasisFn :=
    writeBits (strideWires (2*bits+3) 1 bits) ju
      ((strideWires 4 2 bits).foldl (fun g q => setAt g q false)
        (writeBits (strideWires 3 2 bits) jv
          ([2].foldl (fun g q => setAt g q false)
            ([1].foldl (fun g q => setAt g q false)
              ([0].foldl (fun g q => setAt g q false) (fun _ => false)))))) with hzd
  have hs0 : basisOf shDefs F cc (saW (.var "v") (.var "u")) (fun _ => false) = z := by
    show writeBits (Band.wires shDefs F cc saAcc) (toN (SExpr.evalF shDefs F cc (.var "u")))
          ((Band.wires shDefs F cc saEven).foldl (fun g q => setAt g q false)
            (writeBits (Band.wires shDefs F cc saOdd)
              (toN (SExpr.evalF shDefs F cc (.var "v")))
              ((Band.wires shDefs F cc (Band.one Space.q (.lit 2))).foldl
                (fun g q => setAt g q false)
                ((Band.wires shDefs F cc (Band.one Space.q (.lit 1))).foldl
                  (fun g q => setAt g q false)
                  ((Band.wires shDefs F cc (Band.one Space.q (.lit 0))).foldl
                    (fun g q => setAt g q false) (fun _ => false)))))) = _
    rw [hw1, hw2, hw3, hwO, hwE, hwA, valN_toN (hu _), valN_toN (hv _), hzd]
  -- the four reads of `z`
  have hzB : ∀ j, j < bits → z (saB bits j) = Nat.testBit ju j := by
    intro j hj
    rw [hzd, show saB bits j = (2*bits+3) + 1*j from by simp only [saB]; omega,
        writeBits_stride_at (2*bits+3) 1 ju (by omega) bits _ j hj]
  have hzA : ∀ j, j < bits → z (saA j) = Nat.testBit jv j := by
    intro j hj
    rw [hzd, writeBits_stride_off (2*bits+3) 1 ju bits _ (saA j)
          (fun i hi => by simp only [saA]; omega),
        foldl_setAtC_notMem false _ _ _ (by
          intro q hq
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
          have := List.mem_range.mp hi
          simp only [saA]; omega),
        show saA j = 3 + 2*j from by simp only [saA]; omega,
        writeBits_stride_at 3 2 jv (by omega) bits _ j hj]
  have hzE : ∀ j, j < bits → z (4 + 2*j) = false := by
    intro j hj
    rw [hzd, writeBits_stride_off (2*bits+3) 1 ju bits _ (4 + 2*j) (fun i hi => by omega),
        foldl_setAtC_mem false (strideWires 4 2 bits) _ (4 + 2*j)
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
  have hzL : ∀ w, w < 3 → z w = false := by
    intro w hw
    rw [hzd, writeBits_stride_off (2*bits+3) 1 ju bits _ w (fun i hi => by omega),
        foldl_setAtC_notMem false _ _ _ (by
          intro q hq
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
          omega),
        writeBits_stride_off 3 2 jv bits _ w (fun i hi => by omega)]
    interval_cases w
    · rw [foldl_setAtC_notMem false [2] _ _ (by intro q hq; simp at hq; omega),
          foldl_setAtC_notMem false [1] _ _ (by intro q hq; simp at hq; omega),
          foldl_setAtC_mem false [0] _ _ (by simp)]
    · rw [foldl_setAtC_notMem false [2] _ _ (by intro q hq; simp at hq; omega),
          foldl_setAtC_mem false [1] _ _ (by simp)]
    · rw [foldl_setAtC_mem false [2] _ _ (by simp)]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hw1, hw2, hw3, hwO, hwE, hwA, valN_toN (hu _), valN_toN (hv _),
               List.mem_append] at hp
    simp only [hs0]
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp)
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [swapFold_off saA (saB bits) z 0 bits (fun i hi => by
              simp only [saA, saB]; exact ⟨by omega, by omega⟩), hzL 0 (by omega)]⟩
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [swapFold_off saA (saB bits) z 1 bits (fun i hi => by
              simp only [saA, saB]; exact ⟨by omega, by omega⟩), hzL 1 (by omega)]⟩
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [swapFold_off saA (saB bits) z 2 bits (fun i hi => by
              simp only [saA, saB]; exact ⟨by omega, by omega⟩), hzL 2 (by omega)]⟩
    · -- the ODD band now holds `u`
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 3 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show 3 + 2*q.2 = saA q.2 from by simp only [saA]; omega]
      rw [(swapFold_at saA (saB bits) z bits hwaI hwbI hab bits (le_refl bits) q.2 hlt).1,
          hzB q.2 hlt]
    · -- the ZERO band, untouched
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 4 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe]
      rw [swapFold_off saA (saB bits) z (4 + 2*q.2) bits (fun i hi => by
            simp only [saA, saB]; exact ⟨by omega, by omega⟩), hzE q.2 hlt]
    · -- the ACCUMULATOR now holds `v`
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (2*bits+3) 1 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show (2*bits+3) + 1*q.2 = saB bits q.2 from by simp only [saB]; omega]
      rw [(swapFold_at saA (saB bits) z bits hwaI hwbI hab bits (le_refl bits) q.2 hlt).2,
          hzA q.2 hlt]
  · simp only [hs0]
    exact c_eval_loop_basis (dim := dim)
      (fun s => swapCom dim (saA s) (saB bits s))
      (fun s => swapAct (saA s) (saB bits s)) (List.range bits)
      (fun s hs g => by
        have hsn := List.mem_range.mp hs
        exact swapCell_basis dim (saA s) (saB bits s)
          (by simp only [saA]; omega) (by simp only [saB]; omega) (hab s s hsn hsn) g) _

theorem swapAccMult_meets_its_spec (F : Nat) (c : Ctx) (dim bits : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ))
    (hb0 : 0 < bits) (hdim : 4*bits + 3 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+10) env
            (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple shSwapAccMultReq shDefs F c dim Cm := by
  rw [swapAccMult_lower_G] at hC2
  cases hC2
  exact swapAccMult_correct F c dim bits hnc hb0 hdim

theorem swapAccMult_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) :
    specTriple shSwapAccMultReq shDefs F c 11
      ((List.range 2).foldl
        (fun acc s => Com.useq acc (swapCom 11 (saA s) (saB 2 s))) Com.cskip) :=
  swapAccMult_meets_its_spec F c 11 2 hnc (by omega) (by omega) 0 [] [] _
    (swapAccMult_lower_G 11 2 0 [] [])


/-! ## §N.20 ★★★★★★ **`cAddModN`, OBLIGATION 1 OF 4** — the corpus's DEEPEST parse, discharged

```
gadget cAddModN[q: 4*bits + 3](bits, base, N, cst, ctrl, flag):
  if not cst = 0:
    condAdd(bits, base, cst, ctrl) @ id()
    compareConst(bits, base, N, flag) @ id()
    condSub(bits, base, N, flag) @ id()
    ctrlCompare(bits, base, cst, ctrl, flag) @ id()
    CX(ctrl, flag)
```

★ FIVE statements, FOUR of them composites that are themselves multi-statement, under a
COMPILE-TIME BRANCH — and the lowering is four `toBaseCom_seq` plus four pin quotes.  Every pin is
one that already existed; nothing about this parse needed new machinery.  That is the whole return
on making the pins ENV-, ARG- and FUEL-general back in `62c70414`.

⚠ **THE FUEL BUDGET IS THE ONLY DELICATE PART.**  `.seq` decrements and the body is right-nested,
so from an outer `F+19` the five statements land at `F+16, F+15, F+14, F+13, F+13` — and the
`ite` costs one on top of the call.  `ctrlCompare` needs `+13` and `compareConst` `+13`, which is
what forces `+19` rather than something smaller.

⚠ The guard parses as `ite (isZero cst) skip (chain)` — the TRUE branch is the EMPTY circuit, so
the two branches are `cskip` and the chain, in that order.  At a symbolic `cst` it does not reduce:
`by_cases` then `elab_ite`, the `prepConst` recipe.

★★ This is obligation 1 of the four (CIRCUIT).  Obligation 2 (SEMANTICS) is free via §13.
Obligations 3–4 need each sub-gadget's basis ACTION as a standalone lemma — a `specTriple` is NOT
composable — plus the Beauregard uncompute argument.  See `TRANSPLANT.md`.

⚠ `ccCX_lower` is REFOLDED onto `cxLit_lower_G`: it was that lemma at one fixed control. -/

/-! ## the four sub-gadget commands, named -/

noncomputable abbrev cmCondAdd (dim bits B C CT : Nat) : BaseCom dim :=
  Com.useq (caPM dim B C CT bits)
    (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B)) (caPM dim B C CT bits))

noncomputable abbrev cmCompare (dim bits B N FL : Nat) : BaseCom dim :=
  Com.useq (gateCom dim (ccPrep bits B N))
    (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
      (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
        (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
          (gateCom dim (ccPrep bits B N)))))

noncomputable abbrev cmCtrlCompare (dim bits B C CT FL : Nat) : BaseCom dim :=
  Com.useq (caPM dim B (2^bits - C) CT bits)
    (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
      (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
        (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
          (caPM dim B (2^bits - C) CT bits))))

/-! ## THE LOWERING -/

theorem cAddModN_lower_G (dim bits B N C CT FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+19) env
        (Circ.call "cAddModN"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (if C = 0 then Com.cskip
              else Com.useq (cmCondAdd dim bits B C CT)
                (Com.useq (cmCompare dim bits B N FL)
                  (Com.useq (cmCondAdd dim bits B (2^bits - N) FL)
                    (Com.useq (cmCtrlCompare dim bits B C CT FL)
                      (Com.embedU (BaseUCom.CNOT CT FL)))))) := by
  show (FormalRV.QParam.elabAt shGadgets [] (F+18) env
          (Circ.ite (GPred.isZero (GExpr.lit C)) Circ.skip
            (Circ.seq
              (Circ.call "condAdd"
                [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT] MapExpr.idM)
              (Circ.seq
                (Circ.call "compareConst"
                  [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL] MapExpr.idM)
                (Circ.seq
                  (Circ.call "condSub"
                    [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL] MapExpr.idM)
                  (Circ.seq
                    (Circ.call "ctrlCompare"
                      [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
                      MapExpr.idM)
                    (Circ.CX (GExpr.lit CT) (GExpr.lit FL)))))))).toBaseCom [] dim venv 0 = _
  rw [FormalRV.QParam.elab_ite]
  by_cases hC : C = 0
  · rw [if_pos (show (GPred.isZero (GExpr.lit C)).eval env [] = true by simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hC]), if_pos hC]
    rfl
  · rw [if_neg (show ¬ ((GPred.isZero (GExpr.lit C)).eval env [] = true) by simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hC]),
        if_neg hC]
    show (Circ.seq
            (FormalRV.QParam.elabAt shGadgets [] (F+16) env
              (Circ.call "condAdd"
                [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT] MapExpr.idM))
            (Circ.seq
              (FormalRV.QParam.elabAt shGadgets [] (F+15) env
                (Circ.call "compareConst"
                  [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL] MapExpr.idM))
              (Circ.seq
                (FormalRV.QParam.elabAt shGadgets [] (F+14) env
                  (Circ.call "condSub"
                    [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL] MapExpr.idM))
                (Circ.seq
                  (FormalRV.QParam.elabAt shGadgets [] (F+13) env
                    (Circ.call "ctrlCompare"
                      [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
                      MapExpr.idM))
                  (FormalRV.QParam.elabAt shGadgets [] (F+13) env
                    (Circ.CX (GExpr.lit CT) (GExpr.lit FL))))))).toBaseCom [] dim venv 0 = _
    exact toBaseCom_seq [] venv 0 _ _ _ _ (condAdd_lower_G dim bits B C CT (F+5) env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _ (compareConst_lower_G dim bits B N FL (F+2) env venv)
        (toBaseCom_seq [] venv 0 _ _ _ _ (condSub_lower_G dim bits B N FL (F+2) env venv)
          (toBaseCom_seq [] venv 0 _ _ _ _
            (ctrlCompare_lower_G dim bits B C CT FL F env venv)
            (cxLit_lower_G dim CT FL (F+12) env venv))))


/-! ## §N.21 ★★★★★★ **`cAddModN`'s MATHEMATICS** — obligation 3–4's content, ahead of its plumbing

★ §N.20 discharged the CIRCUIT obligation.  This discharges the only part of the remaining two
that is not plumbing: the Beauregard argument that the accumulator lands on `(u + d*cst) % N`
**and the flag returns to ZERO**.  The second half is the whole point — a flag left dirty is not
an uncompute, and it is the half that a hand-wave would get wrong.

⚠ What is still OWED is the state plumbing: each of the five statements' basis ACTION at the
SHARED state shape `update (update (cuccaro_input_F B false 0 v) flag bf) ctrl bd`, since a
`specTriple` is not composable (§13).  Every ingredient exists — `pmF_eq_prep`,
`applyNat_update_out`, `cuccaro_adder_correct_full`, `cuccaro_compareConstForward_top_carry`,
`prepareConstRead_involutive` — they have not been assembled. -/

/-! ## the BEAUREGARD arithmetic — `cAddModN`'s only real mathematics -/

/-- ★★★★★★ **THE MODULAR ADDER'S CORRECTNESS, AS PURE ARITHMETIC.**

`cAddModN` runs `acc += d*cst`, `flag ^= (acc ≥ N)`, `acc -= N if flag`, `flag ^= d*(acc ≥ cst)`,
`flag ^= d`.  This says the accumulator ends at `(u + d*cst) % N` AND the flag ends at ZERO —
the second half is the whole point, because a flag left dirty is not an uncompute.

⚠ Every hypothesis is load-bearing and each comes from the block's own `requires`/binders:
`2*N ≤ 2^bits` is what stops the FIRST addition wrapping (`u + d*cst < 2N ≤ 2^bits`), and
`cst < N` together with `u < N` is what makes the flag cancel — with `cst ≥ N` the
`ctrlCompare` step reads the wrong side of the comparison and the flag survives. -/
theorem cAddModN_arith (bits N C u : Nat) (bd : Bool)
    (hN : 0 < N) (h2N : 2*N ≤ 2^bits) (hC0 : 0 < C) (hCN : C < N) (hu : u < N) :
    ((u + (if bd then 1 else 0)*C) % 2^bits
        + (if decide (N ≤ (u + (if bd then 1 else 0)*C) % 2^bits) then 1 else 0)
          * (2^bits - N)) % 2^bits
      = (u + (if bd then 1 else 0)*C) % N
    ∧ xor (xor (decide (N ≤ (u + (if bd then 1 else 0)*C) % 2^bits))
            (bd && decide (C ≤
              ((u + (if bd then 1 else 0)*C) % 2^bits
                + (if decide (N ≤ (u + (if bd then 1 else 0)*C) % 2^bits) then 1 else 0)
                  * (2^bits - N)) % 2^bits))) bd = false := by
  -- the FIRST addition does not wrap
  have hsum : u + (if bd then 1 else 0)*C < 2^bits := by
    cases bd
    · simp; omega
    · simp; omega
  have hv1 : (u + (if bd then 1 else 0)*C) % 2^bits = u + (if bd then 1 else 0)*C :=
    Nat.mod_eq_of_lt hsum
  rw [hv1]
  set a := u + (if bd then 1 else 0)*C with ha
  have haN : a < 2*N := by
    rw [ha]; cases bd
    · simp; omega
    · simp; omega
  by_cases hge : N ≤ a
  · -- the conditional subtraction FIRES
    rw [if_pos (by simp [hge]), Nat.one_mul,
        show a + (2^bits - N) = (a - N) + 2^bits from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - N < 2^bits)]
    refine ⟨?_, ?_⟩
    · rw [show a % N = a - N from by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]]
    · rw [decide_eq_true hge]
      cases bd with
      | false =>
          -- `bd = false` forces `a = u < N`, contradicting `hge`
          exfalso; rw [ha] at hge; simp at hge; omega
      | true => rw [show decide (C ≤ a - N) = false from by
                      rw [decide_eq_false_iff_not]
                      rw [ha]; simp; omega]
                rfl
  · -- no subtraction
    rw [if_neg (by simp [hge]), Nat.zero_mul, Nat.add_zero,
        Nat.mod_eq_of_lt (by omega : a < 2^bits)]
    refine ⟨(Nat.mod_eq_of_lt (by omega : a < N)).symm, ?_⟩
    rw [decide_eq_false (by simpa using hge)]
    cases bd with
    | false => rfl
    | true =>
        rw [show decide (C ≤ a) = true from by
              rw [decide_eq_true_iff, ha]; simp]
        rfl


/-! ## §N.22 ★★★★★★ **STATE NORMALISATION** — turning READINGS into a STATE MAP

⚠ §13 says the composable unit is the basis ACTION, and §N.21 supplies the mathematics; what was
missing between them is that the prior design gives its results as READINGS (`cuccaro_target_val`,
`cuccaro_read_val`, the carry) rather than as an equation between STATES.  A composite cannot
consume three numbers — the next statement takes a state.

★ `prep_normalises` and `adder_normalises` close that gap: each maps one `cuccaro_input_F` to
another, so a whole `condAdd` chain collapses to an arithmetic step on `(a, b)`.  Both are proved
by `funext` over `input_F_cases` — every wire is the carry, an odd (`b`) wire, an even (`a`) wire,
or outside the block, and there is no fifth case.

★ `prep_normalises` is used TWICE per `condAdd`, in opposite directions: to LOAD (`a: 0 → K`) and
to CLEAR (`a: K → 0`).  Both are the same lemma because the gate XORs — `K ^^^ K = 0` is the
uncompute. -/

/-- ⚠ off the block, `cuccaro_input_F` is `false` — for ANY `a`, `b` under `2^bits`. -/
theorem input_F_out (B bits a b q : Nat) (ha : a < 2^bits) (hb : b < 2^bits)
    (hout : q < B ∨ B + 2*bits + 1 ≤ q) :
    cuccaro_input_F B false a b q = false := by
  rcases hout with h | h
  · simp [cuccaro_input_F, h]
  · have h1 : ¬ (q < B) := by omega
    have h2 : ¬ (q - B = 0) := by omega
    simp only [cuccaro_input_F, if_neg h1, h2, if_false]
    by_cases h3 : (q - B) % 2 = 1
    · rw [if_pos h3]
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    · rw [if_neg h3]
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))

/-- every wire is the carry, an odd (`b`) wire, an even (`a`) wire, or outside the block. -/
theorem input_F_cases (B bits q : Nat) :
    q < B ∨ q = B ∨ (∃ j, j < bits ∧ q = B + 2*j + 1) ∨ (∃ j, j < bits ∧ q = B + 2*j + 2)
      ∨ B + 2*bits + 1 ≤ q := by
  by_cases h1 : q < B
  · exact Or.inl h1
  by_cases h2 : q = B
  · exact Or.inr (Or.inl h2)
  by_cases h3 : B + 2*bits + 1 ≤ q
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
  by_cases hpar : (q - B) % 2 = 1
  · exact Or.inr (Or.inr (Or.inl ⟨(q - B - 1) / 2, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(q - B - 2) / 2, by omega, by omega⟩)))

/-- ★★★★★★ **THE PREPARE GATE, NORMALISED.**  `cuccaro_prepareConstRead` XORs the constant into the
    `a` register and touches nothing else, so it maps one `cuccaro_input_F` to another.  This is
    what lets a `condAdd`-shaped chain be read as a STATE MAP rather than a per-cell argument —
    and it is used twice per `condAdd`: once to LOAD (`a = 0 → K`) and once to CLEAR
    (`a = K → 0`), since `K ^^^ K = 0`. -/
theorem prep_normalises (bits B K a b : Nat) (hK : K < 2^bits) (ha : a < 2^bits)
    (hb : b < 2^bits) :
    Gate.applyNat (cuccaro_prepareConstRead bits B K) (cuccaro_input_F B false a b)
      = cuccaro_input_F B false (a ^^^ K) b := by
  have hxor : a ^^^ K < 2^bits := Nat.xor_lt_two_pow ha hK
  funext q
  rcases input_F_cases B bits q with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
  · rw [cuccaro_prepareConstRead_at_other bits B K q (fun i hi => by omega),
        input_F_out B bits a b q ha hb (Or.inl h),
        input_F_out B bits (a ^^^ K) b q hxor hb (Or.inl h)]
  · rw [h, cuccaro_prepareConstRead_at_other bits B K B (fun i hi => by omega),
        cuccaro_input_F_at_c_in, cuccaro_input_F_at_c_in]
  · rw [cuccaro_prepareConstRead_at_other bits B K _ (fun i hi => by omega),
        cuccaro_input_F_at_b, cuccaro_input_F_at_b]
  · rw [cuccaro_prepareConstRead_at_read bits B K j hj,
        cuccaro_input_F_at_a, cuccaro_input_F_at_a, Nat.testBit_xor]
  · rw [cuccaro_prepareConstRead_at_other bits B K q (fun i hi => by omega),
        input_F_out B bits a b q ha hb (Or.inr h),
        input_F_out B bits (a ^^^ K) b q hxor hb (Or.inr h)]

/-- ★★★★★★ **THE ADDER, NORMALISED.**  `cuccaro_adder_correct_full` gives three READINGS (target,
    read register, carry); this turns them into ONE state equation, which is what a composite
    needs — the next statement consumes a STATE, not three numbers. -/
theorem adder_normalises (bits B a b : Nat) (ha : a < 2^bits) (hb : b < 2^bits) :
    Gate.applyNat (cuccaro_n_bit_adder_full bits B) (cuccaro_input_F B false a b)
      = cuccaro_input_F B false a ((a + b) % 2^bits) := by
  have hmod : (a + b) % 2^bits < 2^bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
  have hfull := cuccaro_adder_correct_full bits B a b ha hb
  funext q
  rcases input_F_cases B bits q with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
  · rw [cuccaro_n_bit_adder_full_frame_below bits B _ q h,
        input_F_out B bits a b q ha hb (Or.inl h),
        input_F_out B bits a ((a+b) % 2^bits) q ha hmod (Or.inl h)]
  · subst h
    rw [hfull.2.2.2, cuccaro_input_F_at_c_in]
  · rw [cuccaro_input_F_at_b]
    have hT := cuccaro_target_val_testBit bits B
      (Gate.applyNat (cuccaro_n_bit_adder_full bits B) (cuccaro_input_F B false a b)) j hj
    rw [hfull.2.1] at hT
    exact hT.symm
  · rw [cuccaro_input_F_at_a]
    have hR := cuccaro_read_val_testBit bits B
      (Gate.applyNat (cuccaro_n_bit_adder_full bits B) (cuccaro_input_F B false a b)) j hj
    rw [hfull.2.2.1] at hR
    exact hR.symm
  · rw [cuccaro_n_bit_adder_full_frame_above bits B _ q h,
        input_F_out B bits a b q ha hb (Or.inr h),
        input_F_out B bits a ((a+b) % 2^bits) q ha hmod (Or.inr h)]


/-! ## the `condAdd` STEP -/

/-- ★★★★★★ **`condAdd` AS A STATE MAP** — the template every `cAddModN` statement follows.

⚠ **THE CONTROL AND THE SPECTATOR ARE BOTH PARAMETERS, and that is not cosmetic.**  Inside
`cAddModN` the two off-block wires SWAP ROLES: `condAdd(…, ctrl)` is controlled by `ctrl` with
`flag` a spectator, and `condSub(…, flag)` is the SAME gadget controlled by `flag` with `ctrl` a
spectator.  A lemma that fixed either wire would serve one statement and not the other.

⚠ The spectator can only be pulled out through the two `Gate`s (§12d); it CANNOT be pulled out
through `pmF`, because `pmF` READS its control wire — that is what `pmF_eq_prep` is for, and it
must be applied BEFORE any update is moved. -/
theorem condAdd_step (bits B C W1 W2 v : Nat) (b1 b2 : Bool)
    (hC : C < 2^bits) (hv : v < 2^bits)
    (hW1 : W1 < B ∨ B + 2*bits + 1 ≤ W1)
    (hW2 : W2 < B ∨ B + 2*bits + 1 ≤ W2)
    (hne : W2 ≠ W1) :
    pmF B C W1 bits
      (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
        (pmF B C W1 bits (update (update (cuccaro_input_F B false 0 v) W1 b1) W2 b2)))
      = update (update (cuccaro_input_F B false 0
          (((if b1 then C else 0) + v) % 2^bits)) W1 b1) W2 b2 := by
  have hKb : (if b1 then C else 0) < 2^bits := by
    by_cases h : b1
    · rw [if_pos h]; exact hC
    · rw [if_neg h]; exact Nat.two_pow_pos bits
  have hmod : ((if b1 then C else 0) + v) % 2^bits < 2^bits :=
    Nat.mod_lt _ (Nat.two_pow_pos bits)
  have hW1b : ∀ i, i < bits → W1 ≠ B + 2*i + 2 := fun i hi => by omega
  have hPw : gWithin B (B + 2*bits + 1)
      (cuccaro_prepareConstRead bits B (if b1 then C else 0)) :=
    prepareConstRead_within B (B + 2*bits + 1) B _ bits (le_refl B) (by omega)
  have hAw : gWithin B (B + 2*bits + 1) (cuccaro_n_bit_adder_full bits B) :=
    cuccaro_adder_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  -- STEP 1 — the controlled prepare LOADS `b1 * C`
  have h1 : pmF B C W1 bits (update (update (cuccaro_input_F B false 0 v) W1 b1) W2 b2)
      = update (update (cuccaro_input_F B false (if b1 then C else 0) v) W1 b1) W2 b2 := by
    rw [pmF_eq_prep B C W1 bits _ hW1b, update_neq _ _ _ _ hne.symm, update_eq,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ W2 b2 hW2,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ W1 b1 hW1,
        prep_normalises bits B _ 0 v hKb (Nat.two_pow_pos bits) hv, Nat.zero_xor]
  -- STEP 2 — the adder, then STEP 3 — the second prepare CLEARS
  rw [h1, applyNat_update_out B (B + 2*bits + 1) _ hAw _ W2 b2 hW2,
      applyNat_update_out B (B + 2*bits + 1) _ hAw _ W1 b1 hW1,
      adder_normalises bits B _ v hKb hv,
      pmF_eq_prep B C W1 bits _ hW1b, update_neq _ _ _ _ hne.symm, update_eq,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ W2 b2 hW2,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ W1 b1 hW1,
      prep_normalises bits B _ _ _ hKb hKb hmod, Nat.xor_self]


/-! ## §N.23 ★★★★★★ **THE OTHER FOUR STEPS** — `cAddModN`'s five statements, all as STATE MAPS

★ With §N.22's `condAdd_step` these are the five, and every one has the same shape: the block is
restored and only the FLAG moves.  `compare_mid` is the part `compareConst` and `ctrlCompare`
SHARE — it stops one statement short, because the two differ in exactly the closing prepare
(`compareConst` closes with an UNCONTROLLED `ccPrep`, `ctrlCompare` with a CONTROLLED `pmF`).

★ Splitting there is not tidiness: it is what leaves the control's value as the OUTERMOST update,
which is the only reason `pmF_eq_prep` can fire on the closing statement at all.

⚠ `rw` picks the FIRST match, and in `ctrlCompare_step` BOTH the inner and the outer `pmF` match
`pmF_eq_prep`.  Pin the inner one by passing its state explicitly, or the rewrite silently lands on
the wrong statement.

⚠ `ctrlCompare_step` needs NO case split on the control: the `d = 0` branch comes out as
"compare against `2^bits`", which every `v < 2^bits` fails — the same trick as §N.16. -/

/-- ★★★★★★ the COMPARE shape, up to but NOT including the closing prepare.

⚠ The two users differ ONLY in that last statement — `compareConst` closes with an UNCONTROLLED
`ccPrep`, `ctrlCompare` with a CONTROLLED `pmF` — so the shared part has to stop here.  Splitting
it at this point is what lets `pmF_eq_prep` fire on the closing statement with the control's value
still visible as the OUTERMOST update. -/
theorem compare_mid (bits B M FL CT v : Nat) (bf bd : Bool)
    (hM0 : 0 < M) (hMb : M ≤ 2^bits) (hv : v < 2^bits)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) (hCT : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hne : CT ≠ FL) :
    Gate.applyNat (cuccaro_maj_chain_inv bits B)
      (ccAct B bits FL
        (Gate.applyNat (cuccaro_maj_chain bits B)
          (Gate.applyNat (ccPrep bits B M)
            (update (update (cuccaro_input_F B false 0 v) FL bf) CT bd))))
      = update (update (Gate.applyNat (ccPrep bits B M) (cuccaro_input_F B false 0 v)) FL
          (xor bf (decide (M ≤ v)))) CT bd := by
  have hPw : gWithin B (B + 2*bits + 1) (ccPrep bits B M) :=
    prepareConstRead_within B (B + 2*bits + 1) B (2^bits - M) bits (le_refl B) (by omega)
  have hMw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  have hMIw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  rw [applyNat_update_out B (B + 2*bits + 1) _ hPw _ CT bd hCT,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL bf hFL,
      applyNat_update_out B (B + 2*bits + 1) _ hMw _ CT bd hCT,
      applyNat_update_out B (B + 2*bits + 1) _ hMw _ FL bf hFL,
      show Gate.applyNat (cuccaro_maj_chain bits B)
            (Gate.applyNat (ccPrep bits B M) (cuccaro_input_F B false 0 v))
          = Gate.applyNat (cuccaro_compareConstForwardGate bits B M)
              (cuccaro_input_F B false 0 v) from rfl]
  unfold ccAct
  rw [update_neq _ _ _ _ hne.symm, update_eq,
      update_neq _ _ _ _ (show B + 2*bits ≠ CT by omega),
      update_neq _ _ _ _ (show B + 2*bits ≠ FL by omega),
      cuccaro_compareConstForward_top_carry bits B M v hM0 hMb hv,
      FormalRV.Framework.update_comm _ CT FL _ _ hne, update_update,
      applyNat_update_out B (B + 2*bits + 1) _ hMIw _ CT bd hCT,
      applyNat_update_out B (B + 2*bits + 1) _ hMIw _ FL _ hFL,
      show Gate.applyNat (cuccaro_compareConstForwardGate bits B M)
            (cuccaro_input_F B false 0 v)
          = Gate.applyNat (cuccaro_maj_chain bits B)
              (Gate.applyNat (ccPrep bits B M) (cuccaro_input_F B false 0 v)) from rfl,
      cuccaro_maj_chain_inv_after_chain_eq_id bits B _]

/-- ★ `compareConst`'s step: the block is restored and only the FLAG moves. -/
theorem compareConst_step (bits B N FL CT v : Nat) (bf bd : Bool)
    (hN0 : 0 < N) (hNb : N ≤ 2^bits) (hv : v < 2^bits)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) (hCT : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hne : CT ≠ FL) :
    Gate.applyNat (ccPrep bits B N)
      (Gate.applyNat (cuccaro_maj_chain_inv bits B)
        (ccAct B bits FL
          (Gate.applyNat (cuccaro_maj_chain bits B)
            (Gate.applyNat (ccPrep bits B N)
              (update (update (cuccaro_input_F B false 0 v) FL bf) CT bd)))))
      = update (update (cuccaro_input_F B false 0 v) FL (xor bf (decide (N ≤ v)))) CT bd := by
  have hPw : gWithin B (B + 2*bits + 1) (ccPrep bits B N) :=
    prepareConstRead_within B (B + 2*bits + 1) B (2^bits - N) bits (le_refl B) (by omega)
  rw [compare_mid bits B N FL CT v bf bd hN0 hNb hv hFL hCT hne,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ CT bd hCT,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFL,
      prepareConstRead_involutive]

/-- ★ `ctrlCompare`'s step.  ⚠ Both prepares are CONTROLLED, so `pmF_eq_prep` fires twice — and the
    SECOND time only works because `compare_mid` leaves the control's value as the OUTERMOST
    update.  The `d = 0` branch comes out as "compare against `2^bits`", which every `v < 2^bits`
    fails, so no case split on the control is needed until the very last step. -/
theorem ctrlCompare_step (bits B C CT FL v : Nat) (bf bd : Bool)
    (hC0 : 0 < C) (hCb : C ≤ 2^bits) (hv : v < 2^bits)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) (hCT : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hne : CT ≠ FL) :
    pmF B (2^bits - C) CT bits
      (Gate.applyNat (cuccaro_maj_chain_inv bits B)
        (ccAct B bits FL
          (Gate.applyNat (cuccaro_maj_chain bits B)
            (pmF B (2^bits - C) CT bits
              (update (update (cuccaro_input_F B false 0 v) FL bf) CT bd)))))
      = update (update (cuccaro_input_F B false 0 v) FL
          (xor bf (bd && decide (C ≤ v)))) CT bd := by
  have hCTb : ∀ i, i < bits → CT ≠ B + 2*i + 2 := fun i hi => by omega
  have hsel : (if bd then 2^bits - C else 0) = 2^bits - (if bd then C else 2^bits) := by
    by_cases h : bd
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; omega
  have hN0 : 0 < (if bd then C else 2^bits) := by
    by_cases h : bd
    · rw [if_pos h]; exact hC0
    · rw [if_neg h]; exact Nat.two_pow_pos bits
  have hNb : (if bd then C else 2^bits) ≤ 2^bits := by
    by_cases h : bd
    · rw [if_pos h]; exact hCb
    · rw [if_neg h]
  have hbit : decide ((if bd then C else 2^bits) ≤ v) = (bd && decide (C ≤ v)) := by
    by_cases h : bd
    · rw [if_pos h, h, Bool.true_and]
    · simp only [Bool.not_eq_true] at h
      rw [h, if_neg (by simp), Bool.false_and]
      exact decide_eq_false (by omega)
  have hPw : gWithin B (B + 2*bits + 1) (ccPrep bits B (if bd then C else 2^bits)) :=
    prepareConstRead_within B (B + 2*bits + 1) B _ bits (le_refl B) (by omega)
  rw [pmF_eq_prep B (2^bits - C) CT bits
        (update (update (cuccaro_input_F B false 0 v) FL bf) CT bd) hCTb,
      update_eq, hsel]
  rw [compare_mid bits B (if bd then C else 2^bits) FL CT v bf bd hN0 hNb hv hFL hCT hne,
      hbit, pmF_eq_prep B (2^bits - C) CT bits _ hCTb, update_eq, hsel]
  rw [applyNat_update_out B (B + 2*bits + 1) _ hPw _ CT bd hCT,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFL,
      prepareConstRead_involutive]

/-- ★ the closing `CX(ctrl, flag)`. -/
theorem cx_step (B FL CT v : Nat) (bf bd : Bool) (hne : CT ≠ FL) :
    update (update (update (cuccaro_input_F B false 0 v) FL bf) CT bd) FL
        (xor ((update (update (cuccaro_input_F B false 0 v) FL bf) CT bd) FL)
          ((update (update (cuccaro_input_F B false 0 v) FL bf) CT bd) CT))
      = update (update (cuccaro_input_F B false 0 v) FL (xor bf bd)) CT bd := by
  rw [update_neq _ _ _ _ hne.symm, update_eq, update_eq,
      FormalRV.Framework.update_comm _ CT FL _ _ hne, update_update]


/-! ## §N.24 ★★★★★★ **`cAddModN`'s BODY, COMPOSED** — five steps, one state map

★ §N.22 and §N.23 turned each statement into a state map; this chains them and discharges the
result with §N.21's arithmetic.  The accumulator lands on `(u + d*cst) % N` **and the flag returns
to ZERO** — both halves fall out of one `cAddModN_arith`.

⚠ **THE TWO OFF-BLOCK WIRES CHANGE NESTING ORDER BETWEEN STATEMENTS, and that is not avoidable.**
`condAdd_step` wants its CONTROL as the inner update and its spectator outer.  Statement 1 is
controlled by `ctrl`, statement 3 by `flag` — so the state has to be commuted once, between steps 1
and 2, and NOT again.  Commuting where it is not needed is just as fatal as omitting it: the step
lemma then fails to match and the error points at the wrong statement.

⚠ `rw [hval, hflag]` FAILS while `rw [hflag, hval]` succeeds.  The accumulator value occurs INSIDE
the flag expression (the final `ctrlCompare` compares against it), so rewriting the accumulator
first destroys the flag lemma's left-hand side.  Discharge the flag FIRST.

⚠ `condAdd_step` produces `(K + v) % 2^bits` and the arithmetic is stated as
`(v + K*1) % 2^bits`; the two differ in argument order AND in whether the `if` carries the constant
or a `1`.  One `hform` bridges both. -/

/-- ★★★★★★ **`cAddModN`'s BODY, AS ONE STATE MAP.**  Five steps composed and discharged by
    §N.21's arithmetic: the accumulator lands on `(u + d*cst) % N` and the flag RETURNS TO ZERO. -/
theorem cAddModN_chain (bits B N C CT FL u : Nat) (bd : Bool)
    (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hC0 : 0 < C) (hCN : C < N) (hu : u < N)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) (hCT : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hne : CT ≠ FL) :
    (fun g => update g FL (xor (g FL) (g CT)))
      (pmF B (2^bits - C) CT bits
        (Gate.applyNat (cuccaro_maj_chain_inv bits B)
          (ccAct B bits FL
            (Gate.applyNat (cuccaro_maj_chain bits B)
              (pmF B (2^bits - C) CT bits
                (pmF B (2^bits - N) FL bits
                  (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
                   (pmF B (2^bits - N) FL bits
                    (Gate.applyNat (ccPrep bits B N)
                    (Gate.applyNat (cuccaro_maj_chain_inv bits B)
                      (ccAct B bits FL
                        (Gate.applyNat (cuccaro_maj_chain bits B)
                          (Gate.applyNat (ccPrep bits B N)
                            (pmF B C CT bits
                              (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
                               (pmF B C CT bits
                                (update (update (cuccaro_input_F B false 0 u) CT bd)
                                  FL false)))))))))))))))))
      = update (update (cuccaro_input_F B false 0
          ((u + (if bd then 1 else 0) * C) % N)) FL false) CT bd := by
  have hCb : C < 2^bits := by omega
  have hNb : N ≤ 2^bits := by omega
  have hub : u < 2^bits := by omega
  have hKb : (2:Nat)^bits - N < 2^bits := by have := Nat.two_pow_pos bits; omega
  -- STEP 1 — `condAdd`, controlled by `ctrl`; the flag is the SPECTATOR here
  have h1 : pmF B C CT bits (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
        (pmF B C CT bits
          (update (update (cuccaro_input_F B false 0 u) CT bd) FL false)))
      = update (update (cuccaro_input_F B false 0
          (((if bd then C else 0) + u) % 2^bits)) CT bd) FL false :=
    condAdd_step bits B C CT FL u bd false hCb hub hCT hFL hne.symm
  rw [h1, FormalRV.Framework.update_comm _ CT FL _ _ hne]
  set v1 := ((if bd then C else 0) + u) % 2^bits with hv1
  have hv1b : v1 < 2^bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
  -- STEP 2 — `compareConst`
  rw [compareConst_step bits B N FL CT v1 false bd hN0 hNb hv1b hFL hCT hne]
  -- STEP 3 — `condSub` = `condAdd` at `2^bits - N`, controlled by the FLAG
  rw [condAdd_step bits B (2^bits - N) FL CT v1 (xor false (decide (N ≤ v1))) bd
        hKb hv1b hFL hCT hne]
  set v2 := ((if xor false (decide (N ≤ v1)) then 2^bits - N else 0) + v1) % 2^bits with hv2
  have hv2b : v2 < 2^bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
  -- STEP 4 — `ctrlCompare`
  rw [ctrlCompare_step bits B C CT FL v2 (xor false (decide (N ≤ v1))) bd
        hC0 (by omega) hv2b hFL hCT hne]
  -- STEP 5 — the closing `CX(ctrl, flag)`
  rw [show (fun g => update g FL (xor (g FL) (g CT)))
            (update (update (cuccaro_input_F B false 0 v2) FL
              (xor (xor false (decide (N ≤ v1))) (bd && decide (C ≤ v2)))) CT bd)
          = update (update (update (cuccaro_input_F B false 0 v2) FL
              (xor (xor false (decide (N ≤ v1))) (bd && decide (C ≤ v2)))) CT bd) FL
              (xor ((update (update (cuccaro_input_F B false 0 v2) FL
                (xor (xor false (decide (N ≤ v1))) (bd && decide (C ≤ v2)))) CT bd) FL)
                ((update (update (cuccaro_input_F B false 0 v2) FL
                  (xor (xor false (decide (N ≤ v1))) (bd && decide (C ≤ v2)))) CT bd) CT))
          from rfl,
      cx_step B FL CT v2 _ bd hne]
  -- the ARITHMETIC closes both halves at once
  obtain ⟨hval, hflag⟩ := cAddModN_arith bits N C u bd hN0 h2N hC0 hCN hu
  have hform : ∀ (c : Bool) (X : Nat),
      ((if c then 2^bits - N else 0) + X) % 2^bits
        = (X + (if c then 1 else 0) * (2^bits - N)) % 2^bits := by
    intro c X; cases c <;> simp [Nat.add_comm]
  have hA : (if bd then C else 0) + u = u + (if bd then 1 else 0) * C := by
    cases bd <;> simp <;> omega
  simp only [hv2, hv1, Bool.false_xor, hA, hform]
  rw [hflag, hval]


/-! ## §N.25 ★★★★★★ **THE `cAddModN` ROW** — the modular adder, CLOSED

★ Four obligations, all discharged: CIRCUIT (§N.20), SEMANTICS (§13), MATHEMATICS (§N.21) and the
PLUMBING (§N.22–§N.24).  The body's five statements are state maps, they compose, and one
`cAddModN_arith` closes both the accumulator and the flag.

⚠ **THE `assumes` HAS `|0⟩` AT THE FLAG — a `ketConst`, not the `|f⟩` every other row carries** — so
`condAdd_basisOf` does not apply and `cn_basisOf` redoes the bridge for this shape.  The flag being
a CONSTANT rather than a binder is what makes the row's postcondition "the flag is clean" checkable
at all: there is no `f` to hide behind.

⚠ The `if cst = 0` guard never fires under the block's own `requires` (`0 < cst`), so the
lowering's branch is discharged by `if_neg` rather than proved twice.

⚠ `simp only [hs0, update_comm, hchain]` is WRONG: `simp` re-applies `update_comm` to the RESULT
as well as the input, and the cells then read the two off-block wires in the wrong nesting.  Use
`simp only [hs0]` then `rw [update_comm …, hchain]`, so the commute lands once.
⚠ And `hchain` must be BETA-REDUCED first (`simp only [] at hchain`) — `simp only [hs0]` beta-reduces
the goal, after which the chain's `(fun g => …) x` head no longer matches. -/

/-! ## the PINS -/

abbrev cnW (val : SExpr) : Writer :=
  ((((Writer.ketConst false (Band.one Space.q (.var "base"))).tensor
      (Writer.ketE val caOdd)).tensor
    (Writer.ketConst false caEven)).tensor
    (Writer.ketConst false (Band.one Space.q (.var "flag")))).tensor
    (Writer.ketE (.var "d") (Band.one Space.q (.var "ctrl")))

theorem cAddModN_binders : shCAddModNReq.binders
    = [("u", some (SExpr.var "N")), ("d", some (SExpr.lit 2))] := rfl

theorem cAddModN_assumes : shCAddModNReq.assumes
    = some { ket := Ket.w (cnW (.var "u")) } := rfl

theorem cAddModN_ensures : shCAddModNReq.ensures
    = some { ket := Ket.w (cnW (SExpr.mod
        (SExpr.add (.var "u") (SExpr.mul (.var "d") (.var "cst"))) (.var "N"))) } := rfl

/-- ★★★★★ the `assumes` state.  ⚠ The flag is `|0⟩` — a `ketConst`, not the `|f⟩` every other row
    carries — so `condAdd_basisOf` does NOT apply and the bridge is redone for this shape. -/
theorem cn_basisOf (F : Nat) (c : Ctx) (B bits FL CT w jd : Nat) (val : SExpr)
    (hb : SExpr.evalF shDefs F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hval : toN (SExpr.evalF shDefs F c val) = w)
    (hd : SExpr.evalF shDefs F c (SExpr.var "d") = ((jd : Nat) : ℂ))
    (hfl : SExpr.evalF shDefs F c (SExpr.var "flag") = (FL : ℂ))
    (hct : SExpr.evalF shDefs F c (SExpr.var "ctrl") = (CT : ℂ))
    (hw : w < 2^bits)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) :
    basisOf shDefs F c (cnW val) (fun _ => false)
      = update (update (cuccaro_input_F B false 0 w) FL false) CT (Nat.testBit jd 0) := by
  show writeBits (Band.wires shDefs F c (Band.one Space.q (.var "ctrl")))
        (toN (SExpr.evalF shDefs F c (SExpr.var "d")))
        ((Band.wires shDefs F c (Band.one Space.q (.var "flag"))).foldl
          (fun g q => setAt g q false)
          ((Band.wires shDefs F c caEven).foldl (fun g q => setAt g q false)
            (writeBits (Band.wires shDefs F c caOdd)
              (toN (SExpr.evalF shDefs F c val))
              ((Band.wires shDefs F c (Band.one Space.q (.var "base"))).foldl
                (fun g q => setAt g q false) (fun _ => false))))) = _
  rw [wires_one_q shDefs F c _ CT hct, wires_one_q shDefs F c _ FL hfl,
      wires_carry shDefs F c B hb, wires_ca_odd shDefs F c B bits hb hn,
      wires_pc shDefs F c B bits hb hn, valN_toN hd, hval, writeBits_one]
  have hz : ([B].foldl (fun g q => setAt g q false) (fun _ => false)) = (fun _ => false) := by
    funext x; simp [setAt]
  rw [hz]
  congr 1
  funext q
  by_cases hqf : q = FL
  · rw [hqf, foldl_setAtC_mem false [FL] _ FL (by simp), update_eq]
  · rw [foldl_setAtC_notMem false [FL] _ q (by intro x hx; simp at hx; omega),
        update_neq _ _ _ _ hqf]
    rcases input_F_cases B bits q with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
    · rw [foldl_setAtC_notMem false _ _ q (by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have := List.mem_range.mp hi; omega),
          writeBits_stride_off (B+1) 2 w bits _ q (fun i hi => by omega),
          input_F_out B bits 0 w q (Nat.two_pow_pos bits) hw (Or.inl h)]
    · rw [h, foldl_setAtC_notMem false _ _ B (by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have := List.mem_range.mp hi; omega),
          writeBits_stride_off (B+1) 2 w bits _ B (fun i hi => by omega),
          cuccaro_input_F_at_c_in]
    · rw [foldl_setAtC_notMem false _ _ _ (by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have := List.mem_range.mp hi; omega),
          show B + 2*j + 1 = (B+1) + 2*j from by omega,
          writeBits_stride_at (B+1) 2 w (by omega) bits _ j hj,
          show (B+1) + 2*j = B + 2*j + 1 from by omega,
          cuccaro_input_F_at_b]
    · rw [foldl_setAtC_mem false _ _ (B + 2*j + 2) (by
            refine List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
            omega),
          cuccaro_input_F_at_a]
      simp
    · rw [foldl_setAtC_notMem false _ _ q (by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have := List.mem_range.mp hi; omega),
          writeBits_stride_off (B+1) 2 w bits _ q (fun i hi => by omega),
          input_F_out B bits 0 w q (Nat.two_pow_pos bits) hw (Or.inr h)]


/-! ## THE ROW -/

set_option maxHeartbeats 4000000 in
theorem cAddModN_correct (F : Nat) (c : Ctx) (dim bits B N C CT FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hCc : c.lookupVar "cst" = (C : ℂ))
    (hctc : c.lookupVar "ctrl" = (CT : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hC0 : 0 < C) (hCN : C < N)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim) :
    specTriple shCAddModNReq shDefs F c dim
      (Com.useq (cmCondAdd dim bits B C CT)
        (Com.useq (cmCompare dim bits B N FL)
          (Com.useq (cmCondAdd dim bits B (2^bits - N) FL)
            (Com.useq (cmCtrlCompare dim bits B C CT FL)
              (Com.embedU (BaseUCom.CNOT CT FL)))))) := by
  have hCTb : ∀ i, i < bits → CT ≠ B + 2*i + 2 := fun i hi => by omega
  have hFLb : ∀ i, i < bits → FL ≠ B + 2*i + 2 := fun i hi => by omega
  have hPwt : Gate.WellTyped dim (ccPrep bits B N) :=
    cuccaro_prepareConstRead_wellTyped bits B (2^bits - N) dim (by omega)
  have hMwt : Gate.WellTyped dim (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_wellTyped bits B dim (by omega)
  have hMIwt : Gate.WellTyped dim (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_wellTyped bits B dim (by omega)
  have hAwt : Gate.WellTyped dim (cuccaro_n_bit_adder_full bits B) :=
    gate_wellTyped_mono
      (cuccaro_adder_correct_full bits B 0 0 (Nat.two_pow_pos bits)
        (Nat.two_pow_pos bits)).1 (by omega)
  have hpm : ∀ (K W : Nat), W < dim → (∀ i, i < bits → W ≠ B + 2*i + 2) →
      ∀ f, c_eval (caPM dim B K W bits) (pureOf dim f) = pureOf dim (pmF B K W bits f) := by
    intro K W hWd hWb f
    exact c_eval_loop_basis (dim := dim) (pmCell dim 0 B K W) (pmAct B K W) (List.range bits)
      (fun k hk g => pmCell_basis dim B K W k
        (by have := List.mem_range.mp hk; omega) hWd
        (by have := hWb k (List.mem_range.mp hk); omega) g) f
  refine specTriple_of_basis_relabel shCAddModNReq shDefs F c dim _ _ _
    (fun c' =>
      (fun g => update g FL (xor (g FL) (g CT)))
        (pmF B (2^bits - C) CT bits
          (Gate.applyNat (cuccaro_maj_chain_inv bits B)
            (ccAct B bits FL
              (Gate.applyNat (cuccaro_maj_chain bits B)
                (pmF B (2^bits - C) CT bits
                  (pmF B (2^bits - N) FL bits
                   (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
                    (pmF B (2^bits - N) FL bits
                     (Gate.applyNat (ccPrep bits B N)
                      (Gate.applyNat (cuccaro_maj_chain_inv bits B)
                        (ccAct B bits FL
                          (Gate.applyNat (cuccaro_maj_chain bits B)
                            (Gate.applyNat (ccPrep bits B N)
                              (pmF B C CT bits
                               (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
                                (pmF B C CT bits
                                 (basisOf shDefs F c' (cnW (.var "u"))
                                   (fun _ => false)))))))))))))))))))
    cAddModN_assumes cAddModN_ensures rfl rfl ?_
  rw [cAddModN_binders]
  intro ju hju jd hjd
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "d" ((jd : Nat) : ℂ) with hccx
  have hb : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "base") = (B : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hn : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "bits") = (bits : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hNe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "N") = (N : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  have hCe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "cst") = (C : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hCc)
  have hCTe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "ctrl") = (CT : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hctc)
  have hFLe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "flag") = (FL : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc)
  have hu : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hdv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "d") = ((jd : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < N := by rw [valN_toN (valN_var shDefs F c _ N hNc)] at hju; exact hju
  have hjd2 : jd < 2 := by
    simpa [valN_toN (valN_lit shDefs F (c.withVar "u" ((ju : Nat) : ℂ)) 2)] using hjd
  have hjub : ju < 2^bits := by omega
  have hdN : jd = (if Nat.testBit jd 0 then 1 else 0) := by interval_cases jd <;> simp
  have hVb : (ju + (if Nat.testBit jd 0 then 1 else 0) * C) % N < 2^bits := by
    have := Nat.mod_lt (ju + (if Nat.testBit jd 0 then 1 else 0) * C) hN0; omega
  -- the ASSUMES state, and the CHAIN
  have hs0 := cn_basisOf F cc B bits FL CT ju jd (.var "u") (hb _) (hn _)
    (valN_toN (hu _)) (hdv _) (hFLe _) (hCTe _) hjub hFLout
  have hchain := cAddModN_chain bits B N C CT FL ju (Nat.testBit jd 0)
    hN0 h2N hC0 hCN hjuN hFLout hCTout hne
  have hV : toN (SExpr.evalF shDefs F cc
      (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "d") (.var "cst"))) (.var "N")))
      = (ju + (if Nat.testBit jd 0 then 1 else 0) * C) % N := by
    rw [show (if Nat.testBit jd 0 then 1 else 0) * C = jd * C from by rw [← hdN]]
    exact valN_toN (valN_mod _ _ _ _ _ (ju + jd*C) N
      (valN_add _ _ _ _ _ ju (jd*C) (hu _) (valN_mul _ _ _ _ _ jd C (hdv _) (hCe _)))
      (hNe _) hN0)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carry shDefs F cc B (hb _),
               wires_one_q shDefs F cc _ FL (hFLe _), wires_one_q shDefs F cc _ CT (hCTe _),
               wires_ca_odd shDefs F cc B bits (hb _) (hn _),
               wires_pc shDefs F cc B bits (hb _) (hn _),
               hV, valN_toN (hdv _), List.mem_append] at hp
    simp only [] at hchain
    simp only [hs0]
    rw [FormalRV.Framework.update_comm _ FL CT _ _ hne.symm, hchain]
    rcases hp with ((((hp | hp) | hp) | hp) | hp)
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [update_neq _ _ _ _ (show B ≠ CT by omega),
            update_neq _ _ _ _ (show B ≠ FL by omega)]
        exact cuccaro_input_F_at_c_in B false 0 _⟩
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 1 ≠ CT by omega),
          update_neq _ _ _ _ (show B + 2*q.2 + 1 ≠ FL by omega)]
      exact cuccaro_input_F_at_b B q.2 false 0 _
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 2 ≠ CT by omega),
          update_neq _ _ _ _ (show B + 2*q.2 + 2 ≠ FL by omega),
          cuccaro_input_F_at_a B q.2 false 0 _]
      simp
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨hfd, by rw [update_neq _ _ _ _ hne.symm, update_eq]⟩
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨hctd, by rw [update_eq]⟩
  · simp only [hs0]
    refine c_eval_useq_basis _ _ _ _
      (fun f => c_eval_useq_basis _ _ _ _ (hpm C CT hctd hCTb)
        (fun g => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hAwt) (hpm C CT hctd hCTb) g) f)
      (fun f => c_eval_useq_basis _ _ _ _
        (fun g => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hPwt)
          (fun h => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMwt)
            (fun k => c_eval_useq_basis _ _ _ _
              (fun l => ccCX_basis dim B bits FL (by omega) hfd (by omega) l)
              (fun l => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMIwt)
                (c_eval_gateCom _ hPwt) l) k) h) g)
        (fun g => c_eval_useq_basis _ _ _ _
          (fun h => c_eval_useq_basis _ _ _ _ (hpm (2^bits - N) FL hfd hFLb)
            (fun k => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hAwt)
              (hpm (2^bits - N) FL hfd hFLb) k) h)
          (fun h => c_eval_useq_basis _ _ _ _
            (fun k => c_eval_useq_basis _ _ _ _ (hpm (2^bits - C) CT hctd hCTb)
              (fun l => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMwt)
                (fun m => c_eval_useq_basis _ _ _ _
                  (fun o => ccCX_basis dim B bits FL (by omega) hfd (by omega) o)
                  (fun o => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMIwt)
                    (hpm (2^bits - C) CT hctd hCTb) o) m) l) k)
            (fun k => c_eval_cx_basis dim CT FL hctd hfd hne k) h) g) f) _


/-- ★★★★★★ **THE TWO HALVES MEET** for `cAddModN`.
    ⚠ The `if cst = 0` guard never fires under the block's own `requires` (`0 < cst`), so the
    lowering's branch is discharged by `if_neg` rather than proved twice. -/
theorem cAddModN_meets_its_spec (F : Nat) (c : Ctx) (dim bits B N C CT FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hCc : c.lookupVar "cst" = (C : ℂ))
    (hctc : c.lookupVar "ctrl" = (CT : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hC0 : 0 < C) (hCN : C < N)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+19) env
            (Circ.call "cAddModN"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C,
               GExpr.lit CT, GExpr.lit FL] MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCAddModNReq shDefs F c dim Cm := by
  rw [cAddModN_lower_G, if_neg (show ¬ (C = 0) by omega)] at hC2
  cases hC2
  exact cAddModN_correct F c dim bits B N C CT FL hnc hbc hNc hCc hctc hfc
    hN0 h2N hC0 hCN hCTout hFLout hne hdim hctd hfd

/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering.  `bits=3, N=4` makes
    `2*N ≤ 2^bits` TIGHT (8 ≤ 8), and `ctrl`/`flag` sit ABOVE the block `[0,7)`. -/
theorem cAddModN_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((3 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hNc : c.lookupVar "N" = ((4 : Nat) : ℂ)) (hCc : c.lookupVar "cst" = ((1 : Nat) : ℂ))
    (hctc : c.lookupVar "ctrl" = ((8 : Nat) : ℂ))
    (hfc : c.lookupVar "flag" = ((7 : Nat) : ℂ)) :
    specTriple shCAddModNReq shDefs F c 9
      (Com.useq (cmCondAdd 9 3 0 1 8)
        (Com.useq (cmCompare 9 3 0 4 7)
          (Com.useq (cmCondAdd 9 3 0 (2^3 - 4) 7)
            (Com.useq (cmCtrlCompare 9 3 0 1 8 7)
              (Com.embedU (BaseUCom.CNOT 8 7)))))) :=
  cAddModN_meets_its_spec F c 9 3 0 4 1 8 7 hnc hbc hNc hCc hctc hfc
    (by omega) (by norm_num) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    0 [] [] _ (cAddModN_lower_G 9 3 0 4 1 8 7 0 [] [])


/-! ## §N.26 ★★★★★★ **THE BRIDGE TO `FormalRV/Arithmetic/ModMult/`** — a SHAPE identity

★★★ **THE PREVIOUS DESIGN ALREADY PROVES THE MODULAR MULTIPLIER.**  `50_Shor.prog`'s `cAddModN`
body is a TRANSCRIPTION of `sqir_style_controlledModAddConst_candidate`
(`Cuccaro/CuccaroSQIRDirtyFlag/CuccaroModularAddDefinitions.lean:61`): five statements, same order,
same arguments.  The tell was `modMulConst`'s control expression — the `.prog` writes
`2+(2*bits+1)+w` and `mult_control_idx bits j := 2 + (2*bits+1) + j` is that text CHARACTER FOR
CHARACTER.  When a corpus expression looks oddly un-simplified, grep `FormalRV/Arithmetic/` for it
VERBATIM before proving anything.

⚠⚠ I re-derived the accumulator arithmetic from scratch against Mathlib before searching —
`modmult_acc_spec_from` (`ModMult/Internal/Spec.lean:20`) was already my definition, exactly.  All of
it was discarded unlanded.  SEARCH FIRST.

What this section buys: `c_eval_gateCom` (§12) turns every `Gate.applyNat` theorem in
`FormalRV/Arithmetic/` into a `c_eval` theorem, so once the corpus's lowered command IS a `gateCom`,
the whole `ModMult/` layer applies to the corpus rail — in particular
`modmult_prefix_state_eq_from` (the loop invariant AT STATE LEVEL) and
`modmult_acc_spec_from_eq_add_mul_mod` (`= (acc + a*m) % N`), which between them ARE the
`modMulConst` row.

⚠ `gateCom` distributes over `seq` DEFINITIONALLY, and `gateCom dim Gate.I = Com.cskip`, so three of
the four pins below are `rfl` once `caPM` is rewritten.  Only the `prepMasked` fold needs an
induction: `caPM` is a `List.foldl` over `List.range bits` and `sqir_prepareMaskedConstRead` is a
structural recursion, so `List.range_succ` + `List.foldl_append` line the two peels up.

⚠ `pmCell` takes an `off` and `caPM` passes `0`; `0 + FL` is NOT defeq to `FL` at symbolic `FL`, so
`Nat.zero_add` has to be in the `simp` set even though the offset is a literal zero. -/

/-- the `prepMasked` FOLD **is** the `sqir` masked-prep GATE, lowered. -/
theorem caPM_eq_gateCom (dim B C FL : Nat) : ∀ bits,
    caPM dim B C FL bits = gateCom dim (sqir_prepareMaskedConstRead bits B C FL) := by
  intro bits
  induction bits with
  | zero => rfl
  | succ n ih =>
      show (List.range (n+1)).foldl _ _ = _
      rw [List.range_succ, List.foldl_append]
      show Com.useq (caPM dim B C FL n) (pmCell dim 0 B C FL n) = _
      rw [ih]
      show _ = Com.useq (gateCom dim (sqir_prepareMaskedConstRead n B C FL))
                        (gateCom dim (cond (Nat.testBit C n) (Gate.CX FL (B + 2*n + 2)) Gate.I))
      congr 1
      unfold pmCell
      cases Nat.testBit C n <;> simp only [cond_true, cond_false, if_true,
        if_false, Nat.zero_add, Bool.false_eq_true] <;> rfl

/-- `condAdd`'s lowered command IS the `sqir` conditional-add gate. -/
theorem cmCondAdd_eq (dim bits B C CT : Nat) :
    cmCondAdd dim bits B C CT = gateCom dim (sqir_conditionalAddConstGate bits B C CT) := by
  show Com.useq (caPM dim B C CT bits) (Com.useq _ (caPM dim B C CT bits)) = _
  rw [caPM_eq_gateCom]; rfl

/-- `compareConst`'s lowered command IS the `sqir` compare candidate — `rfl`, because
    `ccPrep bits B N` is `cuccaro_prepareConstRead bits B (2^bits - N)` on the nose. -/
theorem cmCompare_eq (dim bits B N FL : Nat) :
    cmCompare dim bits B N FL = gateCom dim (sqir_style_compareConst_candidate bits B N FL) := rfl

/-- `ctrlCompare`'s lowered command IS the `sqir` controlled-compare gate. -/
theorem cmCtrlCompare_eq (dim bits B C CT FL : Nat) :
    cmCtrlCompare dim bits B C CT FL
      = gateCom dim (sqir_controlledCompareConst bits B C CT FL) := by
  show Com.useq (caPM dim B (2^bits - C) CT bits) _ = _
  rw [caPM_eq_gateCom]; rfl

/-- ★★★★★★ **THE BRIDGE**: the corpus's five-statement `cAddModN` body, lowered, IS the previous
    design's `sqir_style_controlledModAddConst_candidate`.  A SHAPE identity — no mathematics. -/
theorem cAddModN_com_eq_gateCom (dim bits B N C CT FL : Nat) :
    Com.useq (cmCondAdd dim bits B C CT)
      (Com.useq (cmCompare dim bits B N FL)
        (Com.useq (cmCondAdd dim bits B (2^bits - N) FL)
          (Com.useq (cmCtrlCompare dim bits B C CT FL)
            (Com.embedU (BaseUCom.CNOT CT FL)))))
      = gateCom dim (sqir_style_controlledModAddConst_candidate bits B N C CT FL) := by
  rw [cmCondAdd_eq, cmCompare_eq, cmCondAdd_eq, cmCtrlCompare_eq]
  rfl


/-! ## §N.27 ★★★★★★ **THE GUARD AND THE LOOP** — `cAddModN` and the ascending fold, as GATES

★ §N.26 pinned the five-statement BODY; these two pin the wrappers around it.  The corpus emits
`Com.cskip` for `cst = 0` and `sqir_style_controlledModAddConst_gate` is `if c = 0 then Gate.I`, and
`gateCom dim Gate.I = Com.cskip` — so the guard matches on the nose and `cAddModN_lower_gate` needs
only a `by_cases`.

★ `modmult_prefix_gate` is `| 0 => Gate.I | k+1 => seq (prefix k) (step k)` — an ASCENDING append,
which is exactly the shape §10's `toBaseCom_unrollAsc` produces
(`(List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip`).  Same induction as
`caPM_eq_gateCom`: `List.range_succ` + `List.foldl_append` line the two peels up, and the step is
`rfl`.  This is the EASY loop shape — `unrollAsc` appends at the end and is seed-independent;
contrast `unrollHead` (prepends and SHIFTS) and `unrollDown` (changes the SEED). -/

/-- the corpus's `cAddModN`, lowered, IS the previous design's TOTAL gate (guard and all). -/
theorem cAddModN_lower_gate (dim bits B N C CT FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+19) env
        (Circ.call "cAddModN"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (sqir_style_controlledModAddConst_gate bits B N C CT FL)) := by
  rw [cAddModN_lower_G]
  congr 1
  unfold sqir_style_controlledModAddConst_gate
  by_cases h : C = 0
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, cAddModN_com_eq_gateCom]

/-- the ASCENDING loop fold IS `modmult_prefix_gate`, lowered. -/
theorem prefixFold_eq_gateCom (dim bits N a : Nat) : ∀ n,
    (List.range n).foldl
        (fun acc k => Com.useq acc (gateCom dim (modmult_step_gate bits N a k))) Com.cskip
      = gateCom dim (modmult_prefix_gate bits N a n) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl


/-! ## §N.28 ★★★★★★ **`modMulConst`'s PARSE IS `modmult_const_gate`** — the CIRCUIT obligation

★ §N.26 gave the cell as a gate, §N.27 gave the fold; this joins them.  `toBaseCom_unrollAsc` turns
the `for` into a `List.foldl` of cells, `mcCell_lower_G` says each cell IS `modmult_step_gate`, and
`prefixFold_eq_gateCom` collapses the fold to `modmult_prefix_gate`.  `modmult_const_gate` is that at
`k = bits`, by `rfl`.

⚠ **THE CELL LANDS AT `0+k`, NOT `k`** — `elab_forRange` emits `("w", lo+k)` and `lo` is the literal
`0`, but `0 + k` is NOT defeq to `k` at symbolic `k`.  So `mcCell_lower_G` must be STATED at `0+k`
and the `modmult_step_gate` side normalised with `Nat.zero_add` inside the proof.  Stating it at `k`
makes the `show` in `modMulConst_lower_G` fail with a shape error that points at the loop, not at the
cell.

⚠ The corpus's map is `MapExpr.gen (GExpr.var "#i")`, which is `MapExpr.idM` UNFOLDED — defeq, so
`cAddModN_lower_gate` (stated with `idM`) applies without a bridge.  The `.prog` writes `@ id()`.

⚠ The cell's arguments are EXPRESSIONS in `w`, not literals — `(a*2^w) % N` and
`2+(2*bits+1)+w` — yet `cAddModN_lower_gate`, which is stated for `GExpr.lit` arguments, applies
directly: `elabAt` EVALUATES arguments before instantiating, and the lookup of `"w"` hits the head of
`("w", 0+k) :: env`, so both sides reduce to the same `Nat`. -/

/-- the loop CELL: one `cAddModN` at `base = 2`, `flag = 1`, is `modmult_step_gate`. -/
theorem mcCell_lower_G (dim bits N a k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env)
      (Circ.call "cAddModN"
        [GExpr.lit bits, GExpr.lit 2, GExpr.lit N,
         ((GExpr.lit a).mul ((GExpr.lit 2).pow (GExpr.var "w"))).mod (GExpr.lit N),
         ((GExpr.lit 2).add (((GExpr.lit 2).mul (GExpr.lit bits)).add
            (GExpr.lit 1))).add (GExpr.var "w"),
         GExpr.lit 1]
        (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (modmult_step_gate bits N a k)) := by
  have h : modmult_step_gate bits N a k
      = sqir_style_controlledModAddConst_gate bits 2 N
          ((a * 2^(0+k)) % N) (2 + (2*bits+1) + (0+k)) 1 := by
    rw [Nat.zero_add]; rfl
  rw [h]
  exact cAddModN_lower_gate dim bits 2 N ((a * 2^(0+k)) % N)
    (2 + (2*bits+1) + (0+k)) 1 F (("w", 0+k) :: env) venv

/-- ★★★★★★ **`modMulConst`'s PARSE IS `modmult_const_gate`.** -/
theorem modMulConst_lower_G (dim bits N a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+21) env
        (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (modmult_const_gate bits N a)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env)
            (Circ.call "cAddModN"
              [GExpr.lit bits, GExpr.lit 2, GExpr.lit N,
               ((GExpr.lit a).mul ((GExpr.lit 2).pow (GExpr.var "w"))).mod (GExpr.lit N),
               ((GExpr.lit 2).add (((GExpr.lit 2).mul (GExpr.lit bits)).add
                  (GExpr.lit 1))).add (GExpr.var "w"),
               GExpr.lit 1]
              (MapExpr.gen (GExpr.var "#i")))) bits).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_unrollAsc [] dim venv 0 _
        (fun k => gateCom dim (modmult_step_gate bits N a k))
        (fun k => mcCell_lower_G dim bits N a k F env venv) bits,
      prefixFold_eq_gateCom]
  rfl



/-! ## §N.29 ★★★★★★ **`modMulConst`'s `assumes` IS `modmult_input_F`** — the ASSUMES obligation

★ Six tensor factors, and they tile `[0, 3*bits+3)` EXACTLY: wires 0/1/2, the stride-2 odd band at
3 carrying `v`, the stride-2 even band at 4 carrying zero, and the CONTIGUOUS band at `2*bits+3`
carrying `u`.  `input_F_cases 2 bits q` is precisely the right five-way split — `q < 2`, `q = 2`,
`q = 2+2j+1`, `q = 2+2j+2`, `2*bits+3 ≤ q` — with the last case sub-split on the `u` band.

★ `modmult_input_F` agrees for a reason worth keeping: wires 0 and 1 come out `false` because
`cuccaro_input_F` returns `false` BELOW its base, and the base here is 2.  The corpus's
`|0⟩_q[0] ⊗ |0⟩_q[1]` is not decoration — it is what makes the two encodings equal off the block.

⚠ **`hju : ju < 2^bits` IS NOT NEEDED, and that is a genuine asymmetry.**  `hjv` IS needed (the
strided odd band feeds `input_F_out`, which reads `jv` off-band), but the `u` band is CONTIGUOUS: it
writes exactly `bits` wires and `modmult_input_F` reads `Nat.testBit ju` on exactly those, so both
sides truncate identically and the bound earns nothing.  Contrast
[[arithmetic-layer-already-proves-vanilla-shor]], where the binder bounds were load-bearing off the
band in THREE separate lemmas — check which it is, do not assume.

⚠ The `u` band is `strideWires (2*bits+3) 1 bits`, so its reads are at `(2*bits+3) + 1*j` and `1*j`
does NOT reduce at symbolic `j`.  Produce the witness in that exact form (`⟨q - (2*bits+3), _, _⟩`)
rather than rewriting afterwards. -/

abbrev mcOdd : Band := Band.strided Space.q (SExpr.lit 3)
  (((SExpr.lit 2).mul (SExpr.var "bits")).add (SExpr.lit 2)) (SExpr.lit 2)
abbrev mcEven : Band := Band.strided Space.q (SExpr.lit 4)
  (((SExpr.lit 2).mul (SExpr.var "bits")).add (SExpr.lit 3)) (SExpr.lit 2)
abbrev mcU : Band := Band.range Space.q
  (((SExpr.lit 2).mul (SExpr.var "bits")).add (SExpr.lit 3))
  (((SExpr.lit 3).mul (SExpr.var "bits")).add (SExpr.lit 3))

theorem wires_mc_odd (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) (hb1 : 1 ≤ bits) :
    Band.wires de F c mcOdd = strideWires 3 2 bits := by
  rw [wires_strided_q de F c _ _ _ 3 (2*bits+2) 2 (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ (2*bits) 2 (valN_mul _ _ _ _ _ 2 bits (valN_lit _ _ _ _) hn)
          (valN_lit _ _ _ _)) (valN_lit _ _ _ _) (by omega)]
  congr 1; omega

theorem wires_mc_even (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) (hb1 : 1 ≤ bits) :
    Band.wires de F c mcEven = strideWires 4 2 bits := by
  rw [wires_strided_q de F c _ _ _ 4 (2*bits+3) 2 (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ (2*bits) 3 (valN_mul _ _ _ _ _ 2 bits (valN_lit _ _ _ _) hn)
          (valN_lit _ _ _ _)) (valN_lit _ _ _ _) (by omega)]
  congr 1; omega

theorem wires_mc_u (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c mcU = strideWires (2*bits+3) 1 bits := by
  rw [wires_range_q de F c _ _ (2*bits+3) (3*bits+3)
        (valN_add _ _ _ _ _ (2*bits) 3 (valN_mul _ _ _ _ _ 2 bits (valN_lit _ _ _ _) hn)
          (valN_lit _ _ _ _))
        (valN_add _ _ _ _ _ (3*bits) 3 (valN_mul _ _ _ _ _ 3 bits (valN_lit _ _ _ _) hn)
          (valN_lit _ _ _ _))]
  congr 1; omega

abbrev mcW : Writer :=
  ((((((Writer.ketConst false (Band.one Space.q (SExpr.lit 0))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 1)))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 2)))).tensor
      (Writer.ketE (SExpr.var "v") mcOdd)).tensor
      (Writer.ketConst false mcEven)).tensor
      (Writer.ketE (SExpr.var "u") mcU))

theorem modMulConst_assumes : shModMulConstReq.assumes = some { ket := Ket.w mcW } := rfl

theorem modMulConst_basisOf (F : Nat) (c : Ctx) (bits ju jv : Nat)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hu : toN (SExpr.evalF shDefs F c (SExpr.var "u")) = ju)
    (hv : toN (SExpr.evalF shDefs F c (SExpr.var "v")) = jv)
    (hb1 : 1 ≤ bits) (hjv : jv < 2^bits) :
    basisOf shDefs F c mcW (fun _ => false) = modmult_input_F bits ju jv := by
  show writeBits (Band.wires shDefs F c mcU) (toN (SExpr.evalF shDefs F c (SExpr.var "u")))
        ((Band.wires shDefs F c mcEven).foldl (fun g q => setAt g q false)
          (writeBits (Band.wires shDefs F c mcOdd)
            (toN (SExpr.evalF shDefs F c (SExpr.var "v")))
            ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 2))).foldl
              (fun g q => setAt g q false)
              ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 1))).foldl
                (fun g q => setAt g q false)
                ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 0))).foldl
                  (fun g q => setAt g q false) (fun _ => false)))))) = _
  rw [wires_mc_u shDefs F c bits hn, wires_mc_even shDefs F c bits hn hb1,
      wires_mc_odd shDefs F c bits hn hb1,
      wires_one_q shDefs F c _ 0 (valN_lit _ _ _ _),
      wires_one_q shDefs F c _ 1 (valN_lit _ _ _ _),
      wires_one_q shDefs F c _ 2 (valN_lit _ _ _ _), hu, hv]
  have hz : ([(2:Nat)].foldl (fun g q => setAt g q false)
      ([(1:Nat)].foldl (fun g q => setAt g q false)
        ([(0:Nat)].foldl (fun g q => setAt g q false) (fun _ => false))))
      = (fun _ : Nat => false) := by funext x; simp [setAt]
  rw [hz]
  funext q
  show _ = modmult_input_F bits ju jv q
  -- the RHS, band by band
  have hmmIn : ∀ x, x < 2*bits+3 ->
      modmult_input_F bits ju jv x = cuccaro_input_F 2 false 0 jv x := by
    intro x hx
    show (if x < 2 + 2*bits + 1 then _ else _) = _
    rw [if_pos (by omega)]
  have hmmU : ∀ x, 2*bits+3 <= x -> x < 3*bits+3 ->
      modmult_input_F bits ju jv x = Nat.testBit ju (x - (2*bits+3)) := by
    intro x h1 h2
    show (if x < 2 + 2*bits + 1 then _ else if x < 2 + 2*bits + 1 + bits then _ else _) = _
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  have hmmOut : ∀ x, 3*bits+3 <= x -> modmult_input_F bits ju jv x = false := by
    intro x h1
    show (if x < 2 + 2*bits + 1 then _ else if x < 2 + 2*bits + 1 + bits then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega)]
  -- the LHS: the u band is OFF for every wire below 2*bits+3
  have hUoff : ∀ (G : BasisFn) x, x < 2*bits+3 ->
      writeBits (strideWires (2*bits+3) 1 bits) ju G x = G x := by
    intro G x hx
    exact writeBits_stride_off (2*bits+3) 1 ju bits G x (by intro i hi; omega)
  have hEoff : ∀ (G : BasisFn) x, (∀ i, i < bits -> x ≠ 4 + 2*i) ->
      (strideWires 4 2 bits).foldl (fun g q => setAt g q false) G x = G x := by
    intro G x hx
    exact foldl_setAtC_notMem false _ _ x (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact (hx i (List.mem_range.mp hi)).symm)
  rcases input_F_cases 2 bits q with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
  · rw [hUoff _ q (by omega), hEoff _ q (by intro i hi; omega),
        writeBits_stride_off 3 2 jv bits _ q (by intro i hi; omega),
        hmmIn q (by omega), input_F_out 2 bits 0 jv q (Nat.two_pow_pos bits) hjv (Or.inl h)]
  · rw [h, hUoff _ 2 (by omega), hEoff _ 2 (by intro i hi; omega),
        writeBits_stride_off 3 2 jv bits _ 2 (by intro i hi; omega),
        hmmIn 2 (by omega)]
    show false = cuccaro_input_F 2 false 0 jv 2
    simp [cuccaro_input_F]
  · have he : 2 + 2*j + 1 = 3 + 2*j := by omega
    rw [he, hUoff _ (3 + 2*j) (by omega), hEoff _ (3 + 2*j) (by intro i hi; omega),
        writeBits_stride_at 3 2 jv (by omega) bits _ j hj,
        hmmIn (3 + 2*j) (by omega)]
    show _ = cuccaro_input_F 2 false 0 jv (3 + 2*j)
    have : cuccaro_input_F 2 false 0 jv (3 + 2*j) = Nat.testBit jv j := by
      show (if 3 + 2*j < 2 then _ else _) = _
      rw [if_neg (by omega)]
      have h1 : 3 + 2*j - 2 = 2*j + 1 := by omega
      simp only [h1]
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    rw [this]
  · have he : 2 + 2*j + 2 = 4 + 2*j := by omega
    rw [he, hUoff _ (4 + 2*j) (by omega)]
    rw [show ((strideWires 4 2 bits).foldl (fun g q => setAt g q false)
          (writeBits (strideWires 3 2 bits) jv (fun _ => false)) (4 + 2*j)) = false from by
      exact foldl_setAtC_mem false _ _ (4 + 2*j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
    rw [hmmIn (4 + 2*j) (by omega)]
    show false = cuccaro_input_F 2 false 0 jv (4 + 2*j)
    have h1 : 4 + 2*j - 2 = 2*j + 2 := by omega
    show false = (if 4 + 2*j < 2 then _ else _)
    rw [if_neg (by omega)]
    simp only [h1]
    rw [if_neg (by omega), if_neg (by omega)]
    simp
  · by_cases hlt : q < 3*bits+3
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < bits ∧ q = (2*bits+3) + 1*j :=
        ⟨q - (2*bits+3), by omega, by omega⟩
      rw [writeBits_stride_at (2*bits+3) 1 ju (by omega) bits _ j hj,
          hmmU _ (by omega) (by omega)]
      congr 1; omega
    · rw [writeBits_stride_off (2*bits+3) 1 ju bits _ q (by intro i hi; omega),
          hEoff _ q (by intro i hi; omega),
          writeBits_stride_off 3 2 jv bits _ q (by intro i hi; omega),
          hmmOut q (by omega)]



/-! ## §N.31 ★★★★★★ **THE TIGHT `WellTyped`** — closing §N.30's dimension gap

★ §N.30 was proved under `hwide : sqir_modmult_rev_anc bits ≤ dim`, i.e. `3*bits+11 ≤ dim`, which
the block's `requires` (`(4*bits)+3 ≤ dim`) does NOT imply for `bits < 8`.  This proves the gate
well-typed at `3*bits+3` instead — one MORE than its highest wire, the top of the `u` band at
`(2*bits+3) + (bits-1) = 3*bits+2` — so `hwide` disappears and the row closes from the corpus's own
`requires` alone.

★ Nothing here is new mathematics: every sub-gate ALREADY has a dim-parametric `_wellTyped`
(`sqir_conditionalAddConstGate_wellTyped`, `sqir_style_compareConst_candidate_wellTyped`,
`sqir_conditionalSubConstGate_wellTyped`, `sqir_prepareMaskedConstRead_wellTyped`,
`cuccaro_maj_chain{,_inv}_wellTyped`).  Only `sqir_controlledCompareConst` lacked one, and it is
five conjuncts of lemmas that exist.

⚠ **THE SHIPPED `modmult_prefix_gate_wellTyped` IS NOT WRONG, IT IS STATED AT A ROOMIER DIMENSION**
(`sqir_modmult_rev_anc bits = 3*bits + 11`, `CuccaroSQIRStyle.lean:105`).  `gate_wellTyped_mono`
only ever RAISES a dimension, so it cannot recover the tight bound — the lemma has to be re-derived
from the sub-gates.  Check what dimension a borrowed `WellTyped` concludes at BEFORE building a row
on it; `3*bits+11 ≤ 4*bits+3` silently demands `bits ≥ 8`. -/

theorem ctrlCompare_wellTyped (bits q_start c controlIdx flagPos dim : Nat)
    (hw : q_start + 2*bits + 1 ≤ dim) (hc : controlIdx < dim) (hf : flagPos < dim)
    (hcd : ∀ i, i < bits → controlIdx ≠ q_start + 2*i + 2)
    (hne : q_start + 2*bits ≠ flagPos) :
    Gate.WellTyped dim (sqir_controlledCompareConst bits q_start c controlIdx flagPos) :=
  ⟨sqir_prepareMaskedConstRead_wellTyped bits q_start (2^bits - c) controlIdx dim hw hc hcd,
   cuccaro_maj_chain_wellTyped bits q_start dim hw,
   ⟨by omega, hf, hne⟩,
   cuccaro_maj_chain_inv_wellTyped bits q_start dim hw,
   sqir_prepareMaskedConstRead_wellTyped bits q_start (2^bits - c) controlIdx dim hw hc hcd⟩

theorem modmult_step_gate_wellTyped_tight (bits N a j dim : Nat)
    (hb1 : 1 ≤ bits) (hj : j < bits) (hdim : 3*bits+3 ≤ dim) :
    Gate.WellTyped dim (modmult_step_gate bits N a j) := by
  have hmc : mult_control_idx bits j = 2*bits + 3 + j := by
    show 2 + (2*bits + 1) + j = _; omega
  show Gate.WellTyped dim (sqir_style_controlledModAddConst_gate bits 2 N
      ((a * 2^j) % N) (mult_control_idx bits j) 1)
  unfold sqir_style_controlledModAddConst_gate
  by_cases hz : (a * 2^j) % N = 0
  · rw [if_pos hz]; show 0 < dim; omega
  · rw [if_neg hz]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact sqir_conditionalAddConstGate_wellTyped bits 2 _ (mult_control_idx bits j) dim
        (by omega) (by rw [hmc]; omega) (by intro i hi; rw [hmc]; omega)
    · exact sqir_style_compareConst_candidate_wellTyped bits 2 N 1 dim
        (by omega) (by omega) (by omega)
    · exact sqir_conditionalSubConstGate_wellTyped bits 2 N 1 dim
        (by omega) (by omega) (by intro i hi; omega)
    · exact ctrlCompare_wellTyped bits 2 _ (mult_control_idx bits j) 1 dim
        (by omega) (by rw [hmc]; omega) (by omega)
        (by intro i hi; rw [hmc]; omega) (by omega)
    · exact ⟨by rw [hmc]; omega, by omega, by rw [hmc]; omega⟩

/-- ★★★★★★ **THE TIGHT `WellTyped`** — at the CORPUS's declared width, not `3*bits+11`. -/
theorem modmult_prefix_gate_wellTyped_tight (bits N a dim : Nat)
    (hb1 : 1 ≤ bits) (hdim : 3*bits+3 ≤ dim) :
    ∀ k, k ≤ bits → Gate.WellTyped dim (modmult_prefix_gate bits N a k) := by
  intro k
  induction k with
  | zero => intro _; show 0 < dim; omega
  | succ n ih =>
      intro hk
      exact ⟨ih (by omega), modmult_step_gate_wellTyped_tight bits N a n dim hb1 (by omega) hdim⟩

/-! ## §N.30 ★★★★★ **`modMulConst_correct`** — proved, but NOT YET THE ROW

★ §12c's transplant driver, `modMulConst_basisOf` for the encoding bridge, and `mcCells` for the
per-cell obligation.  The mathematics is entirely the previous design's:
`modmult_prefix_state_eq_from` then `modmult_acc_spec_from_eq_add_mul_mod`.

✅✅ **THE ROW IS CLOSED** (§N.32).  This was originally proved under a `hwide` hypothesis that the
block's `requires` did not imply; §N.31's tight `WellTyped` removed it.

⚠ `valN_mod` carries a `0 < N` side condition that `valN_add`/`valN_mul` do not — the arity differs
from its siblings.
⚠ The binder bounds arrive as `ju < toN (evalF ((lit 2).pow (var "bits")))`, NOT as `ju < 2^bits`;
`valN_pow` + `valN_toN` convert, and the second binder's context is already `c.withVar "u" ju`. -/

/-! point values of `modmult_input_F`, one per band of the corpus's writer -/
theorem mmI_lt2 (bits ju w q : Nat) (h : q < 2) : modmult_input_F bits ju w q = false := by
  show (if q < 2 + 2*bits + 1 then _ else _) = _
  rw [if_pos (by omega)]; show cuccaro_input_F 2 false 0 w q = false; simp [cuccaro_input_F, h]

theorem mmI_carry (bits ju w : Nat) : modmult_input_F bits ju w 2 = false := by
  show (if 2 < 2 + 2*bits + 1 then _ else _) = _
  rw [if_pos (by omega)]; simp [cuccaro_input_F]

theorem mmI_odd (bits ju w j : Nat) (hj : j < bits) :
    modmult_input_F bits ju w (3 + 2*j) = Nat.testBit w j := by
  show (if 3 + 2*j < 2 + 2*bits + 1 then _ else _) = _
  rw [if_pos (by omega)]
  show cuccaro_input_F 2 false 0 w (3 + 2*j) = _
  show (if 3 + 2*j < 2 then _ else _) = _
  rw [if_neg (by omega)]
  have h1 : 3 + 2*j - 2 = 2*j + 1 := by omega
  simp only [h1]
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1; omega

theorem mmI_even (bits ju w j : Nat) (hj : j < bits) :
    modmult_input_F bits ju w (4 + 2*j) = false := by
  show (if 4 + 2*j < 2 + 2*bits + 1 then _ else _) = _
  rw [if_pos (by omega)]
  show cuccaro_input_F 2 false 0 w (4 + 2*j) = _
  show (if 4 + 2*j < 2 then _ else _) = _
  rw [if_neg (by omega)]
  have h1 : 4 + 2*j - 2 = 2*j + 2 := by omega
  simp only [h1]
  rw [if_neg (by omega), if_neg (by omega)]
  simp

theorem mmI_u (bits ju w j : Nat) (hj : j < bits) :
    modmult_input_F bits ju w ((2*bits+3) + 1*j) = Nat.testBit ju j := by
  show (if (2*bits+3) + 1*j < 2 + 2*bits + 1 then _ else
        if (2*bits+3) + 1*j < 2 + 2*bits + 1 + bits then _ else _) = _
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1; omega


/-- the corpus's `modMulConst` writer, GENERALISED over the accumulator's value expression. -/
abbrev mcWv (val : SExpr) : Writer :=
  ((((((Writer.ketConst false (Band.one Space.q (SExpr.lit 0))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 1)))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 2)))).tensor
      (Writer.ketE val mcOdd)).tensor
      (Writer.ketConst false mcEven)).tensor
      (Writer.ketE (SExpr.var "u") mcU))

theorem mcW_is_mcWv : mcW = mcWv (SExpr.var "v") := rfl

theorem mcCells (F : Nat) (c : Ctx) (dim bits ju w : Nat) (val : SExpr)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hval : toN (SExpr.evalF shDefs F c val) = w)
    (hu : toN (SExpr.evalF shDefs F c (SExpr.var "u")) = ju)
    (hb1 : 1 ≤ bits) (hdim : 3*bits+3 ≤ dim) :
    ∀ p ∈ writerCells shDefs F c (mcWv val),
      p.1 < dim ∧ modmult_input_F bits ju w p.1 = p.2 := by
  intro p hp
  simp only [writerCells, List.mem_append,
    wires_one_q shDefs F c _ 0 (valN_lit _ _ _ _),
    wires_one_q shDefs F c _ 1 (valN_lit _ _ _ _),
    wires_one_q shDefs F c _ 2 (valN_lit _ _ _ _),
    wires_mc_odd shDefs F c bits hn hb1, wires_mc_even shDefs F c bits hn hb1,
    wires_mc_u shDefs F c bits hn, hval, hu, List.mem_map] at hp
  rcases hp with ((((h | h) | h) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_lt2 bits ju w 0 (by omega)⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_lt2 bits ju w 1 (by omega)⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_carry bits ju w⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 3 2 bits q hq
    exact ⟨by simp only [hqe]; omega, by simp only [hqe]; exact mmI_odd bits ju w q.2 hlt⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 4 2 bits q hq
    exact ⟨by simp only [hqe]; omega, by simp only [hqe]; exact mmI_even bits ju w q.2 hlt⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (2*bits+3) 1 bits q hq
    exact ⟨by simp only [hqe]; omega, by simp only [hqe]; exact mmI_u bits ju w q.2 hlt⟩


abbrev mcEnsE : SExpr :=
  SExpr.mod (SExpr.add (.var "v") (SExpr.mul (.var "a") (.var "u"))) (.var "N")

theorem modMulConst_ensures :
    shModMulConstReq.ensures = some { ket := Ket.w (mcWv mcEnsE) } := rfl

theorem modMulConst_binders :
    shModMulConstReq.binders
      = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("v", some (SExpr.var "N"))] := rfl

set_option maxHeartbeats 4000000 in
theorem modMulConst_correct (F : Nat) (c : Ctx) (dim bits N a : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hdim : 3*bits+3 ≤ dim) :
    specTriple shModMulConstReq shDefs F c dim
      (gateCom dim (modmult_const_gate bits N a)) := by
  refine specTriple_of_gate_transplant shModMulConstReq shDefs F c dim
    (modmult_const_gate bits N a) _ _
    (fun c' => modmult_input_F bits (toN (SExpr.evalF shDefs F c' (.var "u")))
                                    (toN (SExpr.evalF shDefs F c' (.var "v"))))
    rfl modMulConst_ensures rfl rfl
    (modmult_prefix_gate_wellTyped_tight bits N a dim hb1 hdim bits (le_refl _)) ?_
  rw [modMulConst_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hccx
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hN : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "N") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  have ha : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "a") = (a : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hac)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hnC : ∀ f, SExpr.evalF shDefs f c (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnc
  have hjuP : ju < 2^bits := by
    rwa [valN_toN (valN_pow _ _ _ _ _ 2 bits (valN_lit _ _ _ _) (hnC _))] at hju
  have hjvN : jv < N := by
    rwa [valN_toN (valN_var _ _ _ _ N
      (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc))] at hjv
  have hens : toN (SExpr.evalF shDefs F cc mcEnsE) = (jv + a * ju) % N :=
    valN_toN (valN_mod _ _ _ _ _ (jv + a*ju) N
      (valN_add _ _ _ _ _ jv (a*ju) (hv _) (valN_mul _ _ _ _ _ a ju (ha _) (hu _))) (hN _) hN0)
  refine ⟨?_, ?_⟩
  · simp only [valN_toN (hu _), valN_toN (hv _)]
    exact modMulConst_basisOf F cc bits ju jv (hn _) (valN_toN (hu _)) (valN_toN (hv _)) hb1
      (by omega)
  · intro p hp
    simp only [valN_toN (hu _), valN_toN (hv _)]
    show _ ∧ Gate.applyNat (modmult_prefix_gate bits N a bits) _ p.1 = p.2
    rw [modmult_prefix_state_eq_from bits N a ju jv bits hb1 hN0 (by omega) h2N hjvN (le_refl _),
        modmult_acc_spec_from_eq_add_mul_mod bits N a ju jv hN0 hjvN hjuP]
    exact mcCells F cc dim bits ju ((jv + a*ju) % N) mcEnsE (hn _) hens
      (valN_toN (hu _)) hb1 hdim p hp


/-! ## §N.32 ★★★★★★ **THE `modMulConst` ROW, CLOSED** -/

/-- ★★★★★★ **THE TWO HALVES MEET** for `modMulConst`. -/
theorem modMulConst_meets_its_spec (F : Nat) (c : Ctx) (dim bits N a : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hdim : 3*bits+3 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+21) env
            (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shModMulConstReq shDefs F c dim Cm := by
  rw [modMulConst_lower_G] at hC2
  cases hC2
  exact modMulConst_correct F c dim bits N a hnc hNc hac hb1 hN0 h2N hdim

/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` from the corpus's OWN lowering.  `bits=3, N=3` keeps
    `2*N ≤ 2^bits` honest (6 ≤ 8) and `dim = 15` is the block's declared `(4*bits)+3`. -/
theorem modMulConst_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((3 : Nat) : ℂ)) (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ))
    (hac : c.lookupVar "a" = ((1 : Nat) : ℂ)) :
    specTriple shModMulConstReq shDefs F c 15 (gateCom 15 (modmult_const_gate 3 3 1)) :=
  modMulConst_meets_its_spec F c 15 3 3 1 hnc hNc hac
    (by omega) (by omega) (by norm_num) (by omega)
    0 [] [] _ (modMulConst_lower_G 15 3 3 1 0 [] [])


/-! ## §N.33 ★★★★★★ **THE `modMulInPlace` ROW, CLOSED** — three statements, all off the shelf

★ `modmult_inplace_candidate bits N a ainv` IS the corpus's three statements
(`ModMultDef.lean:72`): `seq (const_gate a) (seq swap_acc_mult (const_gate ((N-ainv)%N)))`.  And
`modmult_inplace_candidate_state_eq` maps `modmult_input_F bits u 0` to
`modmult_input_F bits ((a*u)%N) 0` — exactly the block's `assumes` and `ensures`, accumulator
cleared and all.  No arithmetic was proved here.

★ The writer differs from `modMulConst`'s in ONE factor: the accumulator band is a `ketConst false`
rather than a `ketE`, because the in-place row starts from a clean accumulator.  Hence `mcW0` /
`mcCells0` alongside `mcWv` / `mcCells`; the five point-value lemmas (`mmI_*`) serve both, which is
why they were factored out.

⚠ **`ainv` NEEDS NO `Ctx` BINDING.**  It appears in the CIRCUIT (as the uncompute constant
`(N-ainv)%N`) but never in the spec's `assumes`/`ensures`, so `c.lookupVar "ainv"` is not a
hypothesis of this row — the linter caught it as unused, and removing it is right, not a weakening.
`(a*ainv)%N = 1` is still required: it is what makes the third statement CLEAR the accumulator.

⚠ The three statements sit at fuels `F+22, F+21, F+21` from an outer `F+24` (at `F+23` they are
`F+21, F+20, F+20`, and the LAST one then cannot reach `modMulConst_lower_G`'s `_+21`).  Choose the
outer fuel so every statement lands on the offset its cell lemma is stated at.
⚠ `rw [toBaseCom_seq]` CANNOT fire — the lemma takes the two sub-lowerings as arguments, and the
goal's `MapExpr.gen (GExpr.var "#i")` / `F+1+21` / literal-vs-expression arguments are defeq but not
syntactic.  Normalise with `show` onto the cell lemmas' exact spelling first. -/

theorem swapCom_eq_gateCom (dim A B : Nat) : swapCom dim A B = gateCom dim (qubit_swap A B) := rfl

theorem swapFold_eq_gateCom (dim bits : Nat) : ∀ k,
    (List.range k).foldl
        (fun acc s => Com.useq acc (swapCom dim (saA s) (saB bits s))) Com.cskip
      = gateCom dim (modmult_swap_acc_mult_aux bits k) := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

theorem modmult_swap_acc_mult_wellTyped_tight (bits dim : Nat) (hb1 : 1 ≤ bits)
    (hdim : 3*bits+3 ≤ dim) :
    ∀ k, k ≤ bits → Gate.WellTyped dim (modmult_swap_acc_mult_aux bits k) := by
  intro k
  induction k with
  | zero => intro _; show 0 < dim; omega
  | succ n ih =>
      intro hk
      refine ⟨ih (by omega), ?_⟩
      have ht : modmult_target_idx n = 2 + 2*n + 1 := rfl
      have hc : mult_control_idx bits n = 2 + (2*bits + 1) + n := rfl
      exact qubit_swap_wellTyped dim _ _ (by rw [ht]; omega) (by rw [hc]; omega)
        (by rw [ht, hc]; omega)

theorem modmult_inplace_candidate_wellTyped_tight (bits N a ainv dim : Nat)
    (hb1 : 1 ≤ bits) (hdim : 3*bits+3 ≤ dim) :
    Gate.WellTyped dim (modmult_inplace_candidate bits N a ainv) :=
  ⟨modmult_prefix_gate_wellTyped_tight bits N a dim hb1 hdim bits (le_refl _),
   modmult_swap_acc_mult_wellTyped_tight bits dim hb1 hdim bits (le_refl _),
   modmult_prefix_gate_wellTyped_tight bits N ((N - ainv) % N) dim hb1 hdim bits (le_refl _)⟩

theorem modMulInPlace_lower_G (dim bits N a ainv F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+24) env
        (Circ.call "modMulInPlace"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (modmult_inplace_candidate bits N a ainv)) := by
  show (Circ.seq
      (FormalRV.QParam.elabAt shGadgets [] (F+1+21) env
        (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a] MapExpr.idM))
      (Circ.seq
        (FormalRV.QParam.elabAt shGadgets [] (F+11+10) env
          (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM))
        (FormalRV.QParam.elabAt shGadgets [] (F+21) env
          (Circ.call "modMulConst"
            [GExpr.lit bits, GExpr.lit N, GExpr.lit ((N - ainv) % N)]
            MapExpr.idM)))).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_seq [] venv 0 _ _ _ _
        (modMulConst_lower_G dim bits N a (F+1) env venv)
        (toBaseCom_seq [] venv 0 _ _ _ _
          (by rw [swapAccMult_lower_G dim bits (F+11) env venv,
                  swapFold_eq_gateCom dim bits bits])
          (modMulConst_lower_G dim bits N ((N - ainv) % N) F env venv))]
  rfl


/-- `modMulInPlace`'s writer: the accumulator band is a `ketConst`, not a `ketE`. -/
abbrev mcW0 (uval : SExpr) : Writer :=
  ((((((Writer.ketConst false (Band.one Space.q (SExpr.lit 0))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 1)))).tensor
      (Writer.ketConst false (Band.one Space.q (SExpr.lit 2)))).tensor
      (Writer.ketConst false mcOdd)).tensor
      (Writer.ketConst false mcEven)).tensor
      (Writer.ketE uval mcU))

theorem modMulInPlace_assumes :
    shModMulInPlaceReq.assumes = some { ket := Ket.w (mcW0 (SExpr.var "u")) } := rfl

theorem modMulInPlace_ensures :
    shModMulInPlaceReq.ensures
      = some { ket := Ket.w (mcW0 (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))) } := rfl

theorem modMulInPlace_binders :
    shModMulInPlaceReq.binders = [("u", some (SExpr.var "N"))] := rfl

theorem mcCells0 (F : Nat) (c : Ctx) (dim bits ju : Nat) (val : SExpr)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hval : toN (SExpr.evalF shDefs F c val) = ju)
    (hb1 : 1 ≤ bits) (hdim : 3*bits+3 ≤ dim) :
    ∀ p ∈ writerCells shDefs F c (mcW0 val),
      p.1 < dim ∧ modmult_input_F bits ju 0 p.1 = p.2 := by
  intro p hp
  simp only [writerCells, List.mem_append,
    wires_one_q shDefs F c _ 0 (valN_lit _ _ _ _),
    wires_one_q shDefs F c _ 1 (valN_lit _ _ _ _),
    wires_one_q shDefs F c _ 2 (valN_lit _ _ _ _),
    wires_mc_odd shDefs F c bits hn hb1, wires_mc_even shDefs F c bits hn hb1,
    wires_mc_u shDefs F c bits hn, hval, List.mem_map] at hp
  rcases hp with ((((h | h) | h) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_lt2 bits ju 0 0 (by omega)⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_lt2 bits ju 0 1 (by omega)⟩
  · obtain ⟨x, hx, rfl⟩ := h; fin_cases hx
    exact ⟨by omega, mmI_carry bits ju 0⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 3 2 bits q hq
    refine ⟨by simp only [hqe]; omega, ?_⟩
    simp only [hqe]; rw [mmI_odd bits ju 0 q.2 hlt]; simp
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 4 2 bits q hq
    exact ⟨by simp only [hqe]; omega, by simp only [hqe]; exact mmI_even bits ju 0 q.2 hlt⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (2*bits+3) 1 bits q hq
    exact ⟨by simp only [hqe]; omega, by simp only [hqe]; exact mmI_u bits ju 0 q.2 hlt⟩


theorem modMulInPlace_basisOf (F : Nat) (c : Ctx) (bits ju : Nat)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hu : toN (SExpr.evalF shDefs F c (SExpr.var "u")) = ju)
    (hb1 : 1 ≤ bits) :
    basisOf shDefs F c (mcW0 (SExpr.var "u")) (fun _ => false)
      = modmult_input_F bits ju 0 := by
  show writeBits (Band.wires shDefs F c mcU) (toN (SExpr.evalF shDefs F c (SExpr.var "u")))
        ((Band.wires shDefs F c mcEven).foldl (fun g q => setAt g q false)
          ((Band.wires shDefs F c mcOdd).foldl (fun g q => setAt g q false)
            ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 2))).foldl
              (fun g q => setAt g q false)
              ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 1))).foldl
                (fun g q => setAt g q false)
                ((Band.wires shDefs F c (Band.one Space.q (SExpr.lit 0))).foldl
                  (fun g q => setAt g q false) (fun _ => false)))))) = _
  rw [wires_mc_u shDefs F c bits hn, wires_mc_even shDefs F c bits hn hb1,
      wires_mc_odd shDefs F c bits hn hb1,
      wires_one_q shDefs F c _ 0 (valN_lit _ _ _ _),
      wires_one_q shDefs F c _ 1 (valN_lit _ _ _ _),
      wires_one_q shDefs F c _ 2 (valN_lit _ _ _ _), hu]
  have hz : ([(2:Nat)].foldl (fun g q => setAt g q false)
      ([(1:Nat)].foldl (fun g q => setAt g q false)
        ([(0:Nat)].foldl (fun g q => setAt g q false) (fun _ => false))))
      = (fun _ : Nat => false) := by funext x; simp [setAt]
  rw [hz]
  funext q
  show _ = modmult_input_F bits ju 0 q
  have hOoff : ∀ (G : BasisFn) x, (∀ i, i < bits → x ≠ 3 + 2*i) →
      (strideWires 3 2 bits).foldl (fun g q => setAt g q false) G x = G x := by
    intro G x hx
    exact foldl_setAtC_notMem false _ _ x (by
      intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact (hx i (List.mem_range.mp hi)).symm)
  have hEoff : ∀ (G : BasisFn) x, (∀ i, i < bits → x ≠ 4 + 2*i) →
      (strideWires 4 2 bits).foldl (fun g q => setAt g q false) G x = G x := by
    intro G x hx
    exact foldl_setAtC_notMem false _ _ x (by
      intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact (hx i (List.mem_range.mp hi)).symm)
  rcases input_F_cases 2 bits q with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
  · rw [writeBits_stride_off (2*bits+3) 1 ju bits _ q (by intro i hi; omega),
        hEoff _ q (by intro i hi; omega), hOoff _ q (by intro i hi; omega),
        mmI_lt2 bits ju 0 q h]
  · rw [h, writeBits_stride_off (2*bits+3) 1 ju bits _ 2 (by intro i hi; omega),
        hEoff _ 2 (by intro i hi; omega), hOoff _ 2 (by intro i hi; omega),
        mmI_carry bits ju 0]
  · have he : 2 + 2*j + 1 = 3 + 2*j := by omega
    rw [he, writeBits_stride_off (2*bits+3) 1 ju bits _ (3+2*j) (by intro i hi; omega),
        hEoff _ (3+2*j) (by intro i hi; omega),
        foldl_setAtC_mem false (strideWires 3 2 bits) _ (3+2*j)
          (show (3 + 2*j) ∈ strideWires 3 2 bits from
            List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩),
        mmI_odd bits ju 0 j hj]
    simp
  · have he : 2 + 2*j + 2 = 4 + 2*j := by omega
    rw [he, writeBits_stride_off (2*bits+3) 1 ju bits _ (4+2*j) (by intro i hi; omega),
        foldl_setAtC_mem false (strideWires 4 2 bits) _ (4+2*j)
          (show (4 + 2*j) ∈ strideWires 4 2 bits from
            List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩),
        mmI_even bits ju 0 j hj]
  · by_cases hlt : q < 3*bits+3
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < bits ∧ q = (2*bits+3) + 1*j :=
        ⟨q - (2*bits+3), by omega, by omega⟩
      rw [writeBits_stride_at (2*bits+3) 1 ju (by omega) bits _ j hj, mmI_u bits ju 0 j hj]
    · rw [writeBits_stride_off (2*bits+3) 1 ju bits _ q (by intro i hi; omega),
          hEoff _ q (by intro i hi; omega), hOoff _ q (by intro i hi; omega)]
      show false = _
      show _ = (if q < 2 + 2*bits + 1 then _ else if q < 2 + 2*bits + 1 + bits then _ else _)
      rw [if_neg (by omega), if_neg (by omega)]


set_option maxHeartbeats 4000000 in
theorem modMulInPlace_correct (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1) (hdim : 3*bits+3 ≤ dim) :
    specTriple shModMulInPlaceReq shDefs F c dim
      (gateCom dim (modmult_inplace_candidate bits N a ainv)) := by
  refine specTriple_of_gate_transplant shModMulInPlaceReq shDefs F c dim
    (modmult_inplace_candidate bits N a ainv) _ _
    (fun c' => modmult_input_F bits (toN (SExpr.evalF shDefs F c' (.var "u"))) 0)
    rfl modMulInPlace_ensures rfl rfl
    (modmult_inplace_candidate_wellTyped_tight bits N a ainv dim hb1 hdim) ?_
  rw [modMulInPlace_binders]
  intro ju hju
  set cc := c.withVar "u" ((ju : Nat) : ℂ) with hccx
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hN : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "N") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  have ha : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "a") = (a : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hac)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < N := by
    rwa [valN_toN (valN_var _ _ _ _ N (by simpa [Ctx.lookupVar] using hNc))] at hju
  have hens : toN (SExpr.evalF shDefs F cc
      (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))) = (a * ju) % N :=
    valN_toN (valN_mod _ _ _ _ _ (a*ju) N
      (valN_mul _ _ _ _ _ a ju (ha _) (hu _)) (hN _) hN0)
  refine ⟨?_, ?_⟩
  · simp only [valN_toN (hu _)]
    exact modMulInPlace_basisOf F cc bits ju (hn _) (valN_toN (hu _)) hb1
  · intro p hp
    simp only [valN_toN (hu _)]
    rw [modmult_inplace_candidate_state_eq bits N a ainv ju hb1 hN0 (by omega) h2N hle hjuN hinv]
    exact mcCells0 F cc dim bits ((a*ju) % N) _ (hn _) hens hb1 hdim p hp

theorem modMulInPlace_meets_its_spec (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1) (hdim : 3*bits+3 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+24) env
            (Circ.call "modMulInPlace"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shModMulInPlaceReq shDefs F c dim Cm := by
  rw [modMulInPlace_lower_G] at hC2
  cases hC2
  exact modMulInPlace_correct F c dim bits N a ainv hnc hNc hac
    hb1 hN0 h2N hle hinv hdim

/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` from the corpus's OWN lowering. -/
theorem modMulInPlace_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((3 : Nat) : ℂ)) (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ))
    (hac : c.lookupVar "a" = ((1 : Nat) : ℂ)) :
    specTriple shModMulInPlaceReq shDefs F c 15
      (gateCom 15 (modmult_inplace_candidate 3 3 1 1)) :=
  modMulInPlace_meets_its_spec F c 15 3 3 1 1 hnc hNc hac
    (by omega) (by omega) (by norm_num) (by omega) (by norm_num) (by omega)
    0 [] [] _ (modMulInPlace_lower_G 15 3 3 1 1 0 [] [])



/-! ## §N.34 ★★★★★ **THE `Gate` ARROW** — `modMulMCP`'s offset, solved by what already exists

★★★ **THE OFFSET PROBLEM IS ALREADY SOLVED IN THE TREE, TWICE OVER.**
`straightLine_c_eval_pureOf` (`CircTwoRailBridge.lean:88`) takes an `off` DIRECTLY and concludes
`c_eval C (pureOf f) = pureOf (Gate.applyNat (gateShift off g) f)`.  And `Circ.toGate?` handles
`.embed o b` by applying `gateShift (o.eval)` at its own arm (`GateLang.lean:1530`).  So `modMulMCP`
does not need a `toBaseCom` transport at all — it needs the `Gate` arrow, which is offset-free, and
lets the existing bridge supply the shift.

⚠⚠ I built a Com-level `comShift` for this first and DELETED it (`dd2ba610`).  It was a SECOND RAIL:
the tree already carries `gateShift` (`QParam/GateLang.lean:567`) and `Gate.shift`
(`Arithmetic/ModMult/ModMultDef.lean:84`), which are CHARACTER-IDENTICAL to each other — a
pre-existing duplicate — and `comShift` would have made a third.  **Search for the existing arrow
before building a transport.**

★ These two lemmas are the loop shape on the `Gate` arrow, twins of §10's `toBaseCom_unrollAsc`.
`Circ.toGate?`'s arms are structurally parallel to `Circ.toBaseCom`'s, so every pin on the corpus's
lowering tower has a short `toGate?` twin — no `dim`, no `Com`, no `off`.

⚠ `straightLine` and `slFwd` BOTH exclude `.embed` (`| _ => false`), which is why the top-level
`modMulMCP` body cannot be handed to `straightLine_c_eval_pureOf` whole.  Decompose the three
statements with §13's `c_eval_useq_basis` and give the middle one to `embed_c_eval_pureOf`, which is
written for exactly that shape: a straight-line body under one `embed`. -/

section GateArrow
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment

/-- the ASCENDING loop, through the `Gate` arrow — the twin of §10's `toBaseCom_unrollAsc`. -/
theorem toGate?_unrollAsc (env : VarEnv) (aenv : ArrEnv)
    (g : Nat → Circ) (gt : Nat → Gate)
    (hg : ∀ k, (g k).toGate? env aenv = some (gt k)) : ∀ n,
    (FormalRV.QParam.unrollAsc g n).toGate? env aenv
      = some ((List.range n).foldl (fun acc k => Gate.seq acc (gt k)) Gate.I) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [FormalRV.QParam.unrollAsc_succ, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      show (match (FormalRV.QParam.unrollAsc g m).toGate? env aenv, (g m).toGate? env aenv with
            | some x, some y => some (Gate.seq x y)
            | _, _ => none) = _
      rw [ih, hg m]

/-- the ascending loop stays inside the straight-line fragment. -/
theorem straightLine_unrollAsc (g : Nat → Circ) (hg : ∀ k, straightLine (g k) = true) : ∀ n,
    straightLine (FormalRV.QParam.unrollAsc g n) = true := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [FormalRV.QParam.unrollAsc_succ]
      show (straightLine _ && straightLine _) = true
      rw [ih, hg m]; rfl


/-! ### the `Gate`-arrow tower, first rung: `qubitSwap` and `swapAccMult`

★ **THE LEAF PINS ARE `rfl`.**  `Circ.toGate?` and `straightLine` on an ELABORATED leaf reduce
outright — no `show`, no `simp`.  A gadget pin is then its `toBaseCom` twin with `dim`, `venv` and
`off` deleted, which is why this arrow is the cheap one to climb.

⚠ The cell is elaborated under `("s", 0+s) :: env` but `toGate?` is called with the OUTER `env`, so
the two envs must be SEPARATE parameters (`env1`, `env2`).  They may differ freely: the elaborated
circuit carries `GExpr.lit` wires, so `toGate?`'s env never reads anything.
⚠ `0+s` again — `simpa using` normalises the cell pin onto `saA s` / `saB bits s`, exactly as
`swapAccMult_lower_G` does on the `toBaseCom` side. -/

theorem qubitSwap_toGate (A B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
      (Circ.call "qubitSwap" [GExpr.lit A, GExpr.lit B] MapExpr.idM)).toGate? env2 []
      = some (qubit_swap A B) := rfl

theorem qubitSwap_straightLine (A B F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
      (Circ.call "qubitSwap" [GExpr.lit A, GExpr.lit B] MapExpr.idM)) = true := rfl

theorem swapAccMult_toGate (bits F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
      (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM)).toGate? env2 []
      = some ((List.range bits).foldl
          (fun acc s => Gate.seq acc (qubit_swap (saA s) (saB bits s))) Gate.I) := by
  show (FormalRV.QParam.unrollAsc
          (fun s => FormalRV.QParam.elabAt shGadgets [] (F+8) (("s", 0+s) :: env1)
            (Circ.call "qubitSwap"
              [GExpr.lit (2 + 2*(0+s) + 1), GExpr.lit (2 + (2*bits+1) + (0+s))]
              MapExpr.idM)) bits).toGate? env2 [] = _
  exact toGate?_unrollAsc env2 [] _ (fun s => qubit_swap (saA s) (saB bits s))
    (fun s => by
      simpa using qubitSwap_toGate (2 + 2*(0+s) + 1) (2 + (2*bits+1) + (0+s)) F _ env2) bits

theorem swapAccMult_straightLine (bits F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+10) env
      (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollAsc
          (fun s => FormalRV.QParam.elabAt shGadgets [] (F+8) (("s", 0+s) :: env)
            (Circ.call "qubitSwap"
              [GExpr.lit (2 + 2*(0+s) + 1), GExpr.lit (2 + (2*bits+1) + (0+s))]
              MapExpr.idM)) bits) = true
  exact straightLine_unrollAsc _ (fun s => qubitSwap_straightLine _ _ F _) bits
/-- the swap fold IS the previous design's `modmult_swap_acc_mult_aux` — the Gate-arrow twin of
    §N.33's `swapFold_eq_gateCom`, same induction. -/
theorem swapGateFold (bits : Nat) : ∀ k,
    (List.range k).foldl
        (fun acc s => Gate.seq acc (qubit_swap (saA s) (saB bits s))) Gate.I
      = modmult_swap_acc_mult_aux bits k := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

/-- ★★★ `swapAccMult`'s parse, on the `Gate` arrow, IS `modmult_swap_acc_mult`. -/
theorem swapAccMult_toGate_gate (bits F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
      (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM)).toGate? env2 []
      = some (modmult_swap_acc_mult bits) := by
  rw [swapAccMult_toGate, swapGateFold]
  rfl


/-! ### the `Gate`-arrow tower, rungs 2–3: the HEAD/DOWN loops and the whole CUCCARO chain

★ `toGate?_unrollHead` / `toGate?_downFrom` and their `straightLine` twins complete the three loop
shapes on this arrow (§N.34 did `unrollAsc`).  With them, `majChain`, `umaChainRev` and their cells
are one `show` + one `rw` each — the SAME proof as the `toBaseCom` twin with `dim`, `venv` and `off`
deleted, and reusing the very same `cuccaro_*_eq_{head,down}Gate` bridges.

⚠ `straightLine_unrollHead` must be `induction n generalizing g` — `unrollHead_succ` peels the FRONT
with a SHIFTED body (`fun k => g (k+1)`), so a fixed `g` cannot carry the induction. `downFrom`
instead generalises the SEED, which is why `straightLine_downFrom` takes `seedC` after `n`.
⚠ The cell fuels are `F+2+4`, not `F+4`: `majChain`'s own call costs 2 before the cells start. -/

theorem toGate?_unrollHead (env : VarEnv) (aenv : ArrEnv) :
    ∀ (n : Nat) (g : Nat → Circ) (gt : Nat → Gate),
      (∀ k, (g k).toGate? env aenv = some (gt k)) →
      (FormalRV.QParam.unrollHead g n).toGate? env aenv = some (headGate gt n) := by
  intro n
  induction n with
  | zero => intro g gt _; rfl
  | succ m ih =>
      intro g gt hg
      rw [FormalRV.QParam.unrollHead_succ]
      show (match (g 0).toGate? env aenv,
                  (FormalRV.QParam.unrollHead (fun k => g (k+1)) m).toGate? env aenv with
            | some x, some y => some (Gate.seq x y)
            | _, _ => none) = _
      rw [hg 0, ih (fun k => g (k+1)) (fun k => gt (k+1)) (fun k => hg (k+1))]
      rfl

theorem toGate?_downFrom (env : VarEnv) (aenv : ArrEnv)
    (g : Nat → Circ) (gt : Nat → Gate)
    (hg : ∀ k, (g k).toGate? env aenv = some (gt k)) :
    ∀ (n : Nat) (seedC : Circ) (seedG : Gate),
      seedC.toGate? env aenv = some seedG →
      (FormalRV.QParam.downFrom g seedC n).toGate? env aenv
        = some (downGate gt seedG n) := by
  intro n
  induction n with
  | zero => intro seedC seedG hs; exact hs
  | succ m ih =>
      intro seedC seedG hs
      rw [FormalRV.QParam.downFrom_succ]
      refine ih (seedC ⨾ g m) (Gate.seq seedG (gt m)) ?_
      show (match seedC.toGate? env aenv, (g m).toGate? env aenv with
            | some x, some y => some (Gate.seq x y)
            | _, _ => none) = _
      rw [hs, hg m]

theorem straightLine_unrollHead (g : Nat → Circ) (hg : ∀ k, straightLine (g k) = true) :
    ∀ n, straightLine (FormalRV.QParam.unrollHead g n) = true := by
  intro n
  induction n generalizing g with
  | zero => rfl
  | succ m ih =>
      rw [FormalRV.QParam.unrollHead_succ]
      show (straightLine _ && straightLine _) = true
      rw [hg 0, ih (fun k => g (k+1)) (fun k => hg (k+1))]; rfl

theorem straightLine_downFrom (g : Nat → Circ) (hg : ∀ k, straightLine (g k) = true) :
    ∀ (n : Nat) (seedC : Circ), straightLine seedC = true →
      straightLine (FormalRV.QParam.downFrom g seedC n) = true := by
  intro n
  induction n with
  | zero => intro seedC hs; exact hs
  | succ m ih =>
      intro seedC hs
      rw [FormalRV.QParam.downFrom_succ]
      refine ih (seedC ⨾ g m) ?_
      show (straightLine _ && straightLine _) = true
      rw [hs, hg m]; rfl

theorem majCell_toGate (a F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
        (Circ.call "MAJ" (litTriple a) MapExpr.idM)).toGate? env2 []
      = some (cuccaro_MAJ a (a+1) (a+2)) := rfl

theorem umaCell_toGate (a F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
        (Circ.call "UMA" (litTriple a) MapExpr.idM)).toGate? env2 []
      = some (cuccaro_UMA a (a+1) (a+2)) := rfl

theorem majCell_straightLine (a F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
      (Circ.call "MAJ" (litTriple a) MapExpr.idM)) = true := rfl

theorem umaCell_straightLine (a F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
      (Circ.call "UMA" (litTriple a) MapExpr.idM)) = true := rfl

theorem majChain_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "majChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toGate? env2 []
      = some (cuccaro_maj_chain N B) := by
  show (FormalRV.QParam.unrollHead
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", 0+k) :: env1)
            (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toGate? env2 [] = _
  rw [toGate?_unrollHead env2 [] N _
        (fun k => cuccaro_MAJ (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => by simpa using majCell_toGate (B + 2*(0+k)) (F+2) _ env2),
      cuccaro_maj_chain_eq_headGate N B]

theorem umaChainRev_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "umaChainRev" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toGate? env2 []
      = some (cuccaro_uma_chain_reverse N B) := by
  show (FormalRV.QParam.downFrom
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", k) :: env1)
            (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) Circ.skip N).toGate? env2 [] = _
  rw [toGate?_downFrom env2 [] _
        (fun k => cuccaro_UMA (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => umaCell_toGate (B + 2*k) (F+2) _ env2) N Circ.skip Gate.I rfl,
      cuccaro_uma_chain_reverse_eq_downGate N B]

theorem majChain_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "majChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollHead
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", 0+k) :: env)
            (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N) = true
  exact straightLine_unrollHead _ (fun k => majCell_straightLine _ (F+2) _) N

theorem umaChainRev_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "umaChainRev" [GExpr.lit N, GExpr.lit B] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.downFrom
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", k) :: env)
            (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) Circ.skip N) = true
  exact straightLine_downFrom _ (fun k => umaCell_straightLine _ (F+2) _) N Circ.skip rfl


/-! ### the `Gate`-arrow tower, rungs 4–5: the PREP folds and `majChainInv`

★ `pcGate` / `pmGate` are the Gate-arrow cells, and their folds are `cuccaro_prepareConstRead` and
`sqir_prepareMaskedConstRead` on the nose — the same `List.range_succ` + `List.foldl_append`
induction as §N.26's `caPM_eq_gateCom`, with `rfl` for the step.

⚠ The prep bodies are the first cells whose CELL depends on `("b", k)`: `pcBodyL` / `pmBodyL` are
`Circ.ite (GPred.testBit …)`, so the pin needs `FormalRV.QParam.elab_ite` and a `by_cases` on
`Nat.testBit C k`, exactly as `pcCell_lower_G` does.  After elaboration the result is env-FREE
(a literal `X`/`CX` or `skip`), which is why `toGate?`'s own env can still be arbitrary.
⚠ `cuccaro_prepareConstRead` uses `cond`, not `if` — rewrite with the Bool equation
(`hb : Nat.testBit C k = false`), not with the `¬` form `by_cases` hands you. -/

def pcGate (B C k : Nat) : Gate := cond (Nat.testBit C k) (Gate.X (B + 2*k + 2)) Gate.I
def pmGate (B C FL k : Nat) : Gate := cond (Nat.testBit C k) (Gate.CX FL (B + 2*k + 2)) Gate.I

theorem pcCell_toGate (B C k F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
        (pcBodyL B C)).toGate? env2 [] = some (pcGate B C k) := by
  rw [Nat.zero_add]
  unfold pcGate
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = true := hbit
    rw [FormalRV.QParam.elab_ite, hp, hbit]; rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = false := by
      simpa using hbit
    have hb : Nat.testBit C k = false := by simpa using hbit
    rw [FormalRV.QParam.elab_ite, hp, hb]; rfl

theorem pmCell_toGate (B C FL k F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
        (pmBodyL B C FL)).toGate? env2 [] = some (pmGate B C FL k) := by
  rw [Nat.zero_add]
  unfold pmGate
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = true := hbit
    rw [FormalRV.QParam.elab_ite, hp, hbit]; rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = false := by
      simpa using hbit
    have hb : Nat.testBit C k = false := by simpa using hbit
    rw [FormalRV.QParam.elab_ite, hp, hb]; rfl

theorem pcCell_straightLine (B C k F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
      (pcBodyL B C)) = true := by
  rw [Nat.zero_add]
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = true := hbit
    rw [FormalRV.QParam.elab_ite, hp]; rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = false := by
      simpa using hbit
    rw [FormalRV.QParam.elab_ite, hp]; rfl

theorem pmCell_straightLine (B C FL k F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
      (pmBodyL B C FL)) = true := by
  rw [Nat.zero_add]
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = true := hbit
    rw [FormalRV.QParam.elab_ite, hp]; rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = false := by
      simpa using hbit
    rw [FormalRV.QParam.elab_ite, hp]; rfl

theorem pcGateFold (B C : Nat) : ∀ bits,
    (List.range bits).foldl (fun acc k => Gate.seq acc (pcGate B C k)) Gate.I
      = cuccaro_prepareConstRead bits B C := by
  intro bits
  induction bits with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

theorem pmGateFold (B C FL : Nat) : ∀ bits,
    (List.range bits).foldl (fun acc k => Gate.seq acc (pmGate B C FL k)) Gate.I
      = sqir_prepareMaskedConstRead bits B C FL := by
  intro bits
  induction bits with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl


theorem prepConst_toGate (bits B C F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "prepConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit C]
          MapExpr.idM)).toGate? env2 []
      = some (cuccaro_prepareConstRead bits B C) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
            (pcBodyL B C)) bits).toGate? env2 [] = _
  rw [toGate?_unrollAsc env2 [] _ (fun k => pcGate B C k)
        (fun k => pcCell_toGate B C k F env1 env2) bits, pcGateFold]

theorem prepMasked_toGate (bits B C FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "prepMasked" [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_prepareMaskedConstRead bits B C FL) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
            (pmBodyL B C FL)) bits).toGate? env2 [] = _
  rw [toGate?_unrollAsc env2 [] _ (fun k => pmGate B C FL k)
        (fun k => pmCell_toGate B C FL k F env1 env2) bits, pmGateFold]

theorem prepConst_straightLine (bits B C F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "prepConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit C] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
            (pcBodyL B C)) bits) = true
  exact straightLine_unrollAsc _ (fun k => pcCell_straightLine B C k F env) bits

theorem prepMasked_straightLine (bits B C FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "prepMasked" [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
        MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
            (pmBodyL B C FL)) bits) = true
  exact straightLine_unrollAsc _ (fun k => pmCell_straightLine B C FL k F env) bits

theorem majinvCell_toGate (a F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
        (Circ.call "MAJinv" (litTriple a) MapExpr.idM)).toGate? env2 []
      = some (cuccaro_MAJ_inv a (a+1) (a+2)) := rfl

theorem majinvCell_straightLine (a F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
      (Circ.call "MAJinv" (litTriple a) MapExpr.idM)) = true := rfl

theorem majChainInv_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "majChainInv" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toGate? env2 []
      = some (cuccaro_maj_chain_inv N B) := by
  show (FormalRV.QParam.downFrom
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", k) :: env1)
            (Circ.call "MAJinv" (litTriple (B + 2*k)) MapExpr.idM)) Circ.skip N).toGate? env2 [] = _
  rw [toGate?_downFrom env2 [] _
        (fun k => cuccaro_MAJ_inv (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => majinvCell_toGate (B + 2*k) (F+2) _ env2) N Circ.skip Gate.I rfl,
      cuccaro_maj_chain_inv_eq_downGate N B]

theorem majChainInv_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "majChainInv" [GExpr.lit N, GExpr.lit B] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.downFrom
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", k) :: env)
            (Circ.call "MAJinv" (litTriple (B + 2*k)) MapExpr.idM)) Circ.skip N) = true
  exact straightLine_downFrom _ (fun k => majinvCell_straightLine _ (F+2) _) N Circ.skip rfl


/-! ### the `Gate`-arrow tower, rungs 6–7: `adder` and `cAddModN`'s four statements

★ `toGate?_seq` / `straightLine_seq` are the twins of §13's `toBaseCom_seq`, and with them a
five-statement gadget is ONE `show` naming the `Circ.seq` spine plus one nested `exact`.

⚠ A LEAF PIN NEEDS A LITERAL SUCCESSOR IN ITS FUEL.  `cxLit_toGate` at a bare `F` is not `rfl`:
`elabAt` matches on the fuel first, so a symbolic `F` is stuck.  State it at `F+1`.
⚠ `adder`'s cells are at `F+4` from an outer `F+8`, but a STANDALONE `majChain` call at `F+8` has
its cells at `F+6`.  Hence the unroll-level lemmas alongside the gadget-level ones. -/

theorem toGate?_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ) (x y : Gate)
    (ha : a.toGate? env aenv = some x) (hb : b.toGate? env aenv = some y) :
    (Circ.seq a b).toGate? env aenv = some (Gate.seq x y) := by
  show (match a.toGate? env aenv, b.toGate? env aenv with
        | some x, some y => some (Gate.seq x y)
        | _, _ => none) = _
  rw [ha, hb]

theorem straightLine_seq (a b : Circ) (ha : straightLine a = true) (hb : straightLine b = true) :
    straightLine (Circ.seq a b) = true := by
  show (straightLine a && straightLine b) = true
  rw [ha, hb]; rfl

theorem majChain_unroll_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.unrollHead
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env1)
          (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toGate? env2 []
      = some (cuccaro_maj_chain N B) := by
  rw [toGate?_unrollHead env2 [] N _
        (fun k => cuccaro_MAJ (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => by simpa using majCell_toGate (B + 2*(0+k)) F _ env2),
      cuccaro_maj_chain_eq_headGate N B]

theorem umaChainRev_unroll_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env1)
          (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N).toGate? env2 []
      = some (cuccaro_uma_chain_reverse N B) := by
  show (FormalRV.QParam.downFrom _ Circ.skip N).toGate? env2 [] = _
  rw [toGate?_downFrom env2 [] _
        (fun k => cuccaro_UMA (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => umaCell_toGate (B + 2*k) F _ env2) N Circ.skip Gate.I rfl,
      cuccaro_uma_chain_reverse_eq_downGate N B]

theorem majChain_unroll_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.unrollHead
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env)
          (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N) = true :=
  straightLine_unrollHead _ (fun k => majCell_straightLine _ F _) N

theorem umaChainRev_unroll_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env)
          (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N) = true :=
  straightLine_downFrom _ (fun k => umaCell_straightLine _ F _) N Circ.skip rfl

theorem adder_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "adder" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toGate? env2 []
      = some (cuccaro_n_bit_adder_full N B) := by
  show (match (FormalRV.QParam.unrollHead
                 (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env1)
                   (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toGate? env2 [],
              (FormalRV.QParam.unrollDown
                 (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env1)
                   (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N).toGate? env2 [] with
         | some x, some y => some (Gate.seq x y)
         | _, _ => none) = _
  rw [majChain_unroll_toGate N B F env1 env2, umaChainRev_unroll_toGate N B F env1 env2]
  rfl

theorem adder_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "adder" [GExpr.lit N, GExpr.lit B] MapExpr.idM)) = true := by
  show (straightLine (FormalRV.QParam.unrollHead
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env)
            (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N)
        && straightLine (FormalRV.QParam.unrollDown
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env)
            (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N)) = true
  rw [majChain_unroll_straightLine N B F env, umaChainRev_unroll_straightLine N B F env]; rfl


theorem condAdd_toGate (bits B C FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+11) env1
        (Circ.call "condAdd" [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_conditionalAddConstGate bits B C FL) := by
  show (match (FormalRV.QParam.elabAt shGadgets [] (F+9) env1
                (Circ.call "prepMasked"
                  [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
                  MapExpr.idM)).toGate? env2 [],
              (Circ.seq
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
                  (Circ.call "adder" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
                  (Circ.call "prepMasked"
                    [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
                    MapExpr.idM))).toGate? env2 [] with
         | some x, some y => some (Gate.seq x y)
         | _, _ => none) = _
  rw [prepMasked_toGate bits B C FL (F+1) env1 env2]
  show (match (some _ : Option Gate),
              (match (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
                        (Circ.call "adder" [GExpr.lit bits, GExpr.lit B]
                          MapExpr.idM)).toGate? env2 [],
                    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
                        (Circ.call "prepMasked"
                          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
                          MapExpr.idM)).toGate? env2 [] with
               | some x, some y => some (Gate.seq x y)
               | _, _ => none) with
         | some x, some y => some (Gate.seq x y)
         | _, _ => none) = _
  rw [adder_toGate bits B F env1 env2, prepMasked_toGate bits B C FL F env1 env2]
  rfl

theorem condAdd_straightLine (bits B C FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+11) env
      (Circ.call "condAdd" [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
        MapExpr.idM)) = true := by
  show (straightLine (FormalRV.QParam.elabAt shGadgets [] (F+9) env
          (Circ.call "prepMasked"
            [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
        && (straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
              (Circ.call "adder" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
            && straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
              (Circ.call "prepMasked"
                [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
                MapExpr.idM)))) = true
  rw [prepMasked_straightLine bits B C FL (F+1) env, adder_straightLine bits B F env,
      prepMasked_straightLine bits B C FL F env]; rfl


theorem cxLit_toGate (a b F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+1) env1
      (Circ.CX (GExpr.lit a) (GExpr.lit b))).toGate? env2 [] = some (Gate.CX a b) := rfl

theorem cxLit_straightLine (a b F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+1) env1
      (Circ.CX (GExpr.lit a) (GExpr.lit b))) = true := rfl

theorem compareConst_toGate (bits B N FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+13) env1
        (Circ.call "compareConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_style_compareConst_candidate bits B N FL) := by
  show (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))).toGate? env2 [] = _
  exact toGate?_seq env2 [] _ _ _ _ (prepConst_toGate bits B (2^bits - N) (F+3) env1 env2)
    (toGate?_seq env2 [] _ _ _ _ (majChain_toGate bits B (F+2) env1 env2)
      (toGate?_seq env2 [] _ _ _ _ (cxLit_toGate (B + 2*bits) FL (F+8) env1 env2)
        (toGate?_seq env2 [] _ _ _ _ (majChainInv_toGate bits B F env1 env2)
          (prepConst_toGate bits B (2^bits - N) F env1 env2))))

theorem compareConst_straightLine (bits B N FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+13) env
      (Circ.call "compareConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
        MapExpr.idM)) = true := by
  show straightLine (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))) = true
  exact straightLine_seq _ _ (prepConst_straightLine bits B (2^bits - N) (F+3) env)
    (straightLine_seq _ _ (majChain_straightLine bits B (F+2) env)
      (straightLine_seq _ _ (cxLit_straightLine (B + 2*bits) FL (F+8) env)
        (straightLine_seq _ _ (majChainInv_straightLine bits B F env)
          (prepConst_straightLine bits B (2^bits - N) F env))))

theorem ctrlCompare_toGate (bits B C CT FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+13) env1
        (Circ.call "ctrlCompare"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_controlledCompareConst bits B C CT FL) := by
  show (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))).toGate? env2 [] = _
  exact toGate?_seq env2 [] _ _ _ _ (prepMasked_toGate bits B (2^bits - C) CT (F+3) env1 env2)
    (toGate?_seq env2 [] _ _ _ _ (majChain_toGate bits B (F+2) env1 env2)
      (toGate?_seq env2 [] _ _ _ _ (cxLit_toGate (B + 2*bits) FL (F+8) env1 env2)
        (toGate?_seq env2 [] _ _ _ _ (majChainInv_toGate bits B F env1 env2)
          (prepMasked_toGate bits B (2^bits - C) CT F env1 env2))))

theorem ctrlCompare_straightLine (bits B C CT FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+13) env
      (Circ.call "ctrlCompare"
        [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
        MapExpr.idM)) = true := by
  show straightLine (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))) = true
  exact straightLine_seq _ _ (prepMasked_straightLine bits B (2^bits - C) CT (F+3) env)
    (straightLine_seq _ _ (majChain_straightLine bits B (F+2) env)
      (straightLine_seq _ _ (cxLit_straightLine (B + 2*bits) FL (F+8) env)
        (straightLine_seq _ _ (majChainInv_straightLine bits B F env)
          (prepMasked_straightLine bits B (2^bits - C) CT F env))))


/-! ### the `Gate`-arrow tower, TOP: `cAddModN` → `modMulConst` → `modMulInPlace`

★ The tower is complete: `modMulInPlace`'s parse, on the `Gate` arrow, IS
`modmult_inplace_candidate` — and it is straight-line, which is the pair
`embed_c_eval_pureOf` asks for.  `modMulMCP`'s embedded statement is now reachable.

⚠ `mcCell_toGate` is where the TWO envs earn their keep: the cell is elaborated under
`("w", 0+k) :: env1` and its `toGate?` runs at `env2`.  Everything below it inherits the split. -/

theorem condSub_toGate (bits B N FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+12) env1
        (Circ.call "condSub" [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_conditionalSubConstGate bits B N FL) :=
  condAdd_toGate bits B (2^bits - N) FL F env1 env2

theorem condSub_straightLine (bits B N FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+12) env
      (Circ.call "condSub" [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
        MapExpr.idM)) = true :=
  condAdd_straightLine bits B (2^bits - N) FL F env

set_option maxHeartbeats 1000000 in
theorem cAddModN_toGate (bits B N C CT FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+19) env1
        (Circ.call "cAddModN"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_style_controlledModAddConst_gate bits B N C CT FL) := by
  show (FormalRV.QParam.elabAt shGadgets [] (F+18) env1
          (Circ.ite (GPred.isZero (GExpr.lit C)) Circ.skip _)).toGate? env2 [] = _
  rw [FormalRV.QParam.elab_ite]
  unfold sqir_style_controlledModAddConst_gate
  by_cases hC : C = 0
  · rw [if_pos (show (GPred.isZero (GExpr.lit C)).eval env1 [] = true by
          simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hC]), if_pos hC]
    rfl
  · rw [if_neg (show ¬ ((GPred.isZero (GExpr.lit C)).eval env1 [] = true) by
          simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hC]), if_neg hC]
    show (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))).toGate? env2 [] = _
    exact toGate?_seq env2 [] _ _ _ _ (condAdd_toGate bits B C CT (F+5) env1 env2)
      (toGate?_seq env2 [] _ _ _ _ (compareConst_toGate bits B N FL (F+2) env1 env2)
        (toGate?_seq env2 [] _ _ _ _ (condSub_toGate bits B N FL (F+2) env1 env2)
          (toGate?_seq env2 [] _ _ _ _ (ctrlCompare_toGate bits B C CT FL F env1 env2)
            (cxLit_toGate CT FL (F+12) env1 env2))))

set_option maxHeartbeats 1000000 in
theorem cAddModN_straightLine (bits B N C CT FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+19) env
      (Circ.call "cAddModN"
        [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
        MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.elabAt shGadgets [] (F+18) env
          (Circ.ite (GPred.isZero (GExpr.lit C)) Circ.skip _)) = true
  rw [FormalRV.QParam.elab_ite]
  by_cases hC : C = 0
  · rw [if_pos (show (GPred.isZero (GExpr.lit C)).eval env [] = true by
          simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hC])]
    rfl
  · rw [if_neg (show ¬ ((GPred.isZero (GExpr.lit C)).eval env [] = true) by
          simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hC])]
    show straightLine (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))) = true
    exact straightLine_seq _ _ (condAdd_straightLine bits B C CT (F+5) env)
      (straightLine_seq _ _ (compareConst_straightLine bits B N FL (F+2) env)
        (straightLine_seq _ _ (condSub_straightLine bits B N FL (F+2) env)
          (straightLine_seq _ _ (ctrlCompare_straightLine bits B C CT FL F env)
            (cxLit_straightLine CT FL (F+12) env))))

theorem prefixGateFold (bits N a : Nat) : ∀ n,
    (List.range n).foldl (fun acc k => Gate.seq acc (modmult_step_gate bits N a k)) Gate.I
      = modmult_prefix_gate bits N a n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl


theorem mcCell_toGate (bits N a k F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env1)
      (Circ.call "cAddModN"
        [GExpr.lit bits, GExpr.lit 2, GExpr.lit N,
         ((GExpr.lit a).mul ((GExpr.lit 2).pow (GExpr.var "w"))).mod (GExpr.lit N),
         ((GExpr.lit 2).add (((GExpr.lit 2).mul (GExpr.lit bits)).add
            (GExpr.lit 1))).add (GExpr.var "w"),
         GExpr.lit 1]
        (MapExpr.gen (GExpr.var "#i")))).toGate? env2 []
      = some (modmult_step_gate bits N a k) := by
  have h : modmult_step_gate bits N a k
      = sqir_style_controlledModAddConst_gate bits 2 N
          ((a * 2^(0+k)) % N) (2 + (2*bits+1) + (0+k)) 1 := by
    rw [Nat.zero_add]; rfl
  rw [h]
  exact cAddModN_toGate bits 2 N ((a * 2^(0+k)) % N)
    (2 + (2*bits+1) + (0+k)) 1 F (("w", 0+k) :: env1) env2

theorem mcCell_straightLine (bits N a k F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env1)
      (Circ.call "cAddModN"
        [GExpr.lit bits, GExpr.lit 2, GExpr.lit N,
         ((GExpr.lit a).mul ((GExpr.lit 2).pow (GExpr.var "w"))).mod (GExpr.lit N),
         ((GExpr.lit 2).add (((GExpr.lit 2).mul (GExpr.lit bits)).add
            (GExpr.lit 1))).add (GExpr.var "w"),
         GExpr.lit 1]
        (MapExpr.gen (GExpr.var "#i")))) = true :=
  cAddModN_straightLine bits 2 N ((a * 2^(0+k)) % N)
    (2 + (2*bits+1) + (0+k)) 1 F (("w", 0+k) :: env1)

theorem modMulConst_toGate (bits N a F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+21) env1
        (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a]
          MapExpr.idM)).toGate? env2 []
      = some (modmult_const_gate bits N a) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env1)
            (Circ.call "cAddModN"
              [GExpr.lit bits, GExpr.lit 2, GExpr.lit N,
               ((GExpr.lit a).mul ((GExpr.lit 2).pow (GExpr.var "w"))).mod (GExpr.lit N),
               ((GExpr.lit 2).add (((GExpr.lit 2).mul (GExpr.lit bits)).add
                  (GExpr.lit 1))).add (GExpr.var "w"),
               GExpr.lit 1]
              (MapExpr.gen (GExpr.var "#i")))) bits).toGate? env2 [] = _
  rw [toGate?_unrollAsc env2 [] _ (fun k => modmult_step_gate bits N a k)
        (fun k => mcCell_toGate bits N a k F env1 env2) bits, prefixGateFold]
  rfl

theorem modMulConst_straightLine (bits N a F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+21) env1
      (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a]
        MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env1)
            (Circ.call "cAddModN" _ (MapExpr.gen (GExpr.var "#i")))) bits) = true
  exact straightLine_unrollAsc _ (fun k => mcCell_straightLine bits N a k F env1) bits

theorem modMulInPlace_toGate (bits N a ainv F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+24) env1
        (Circ.call "modMulInPlace"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM)).toGate? env2 []
      = some (modmult_inplace_candidate bits N a ainv) := by
  show (Circ.seq
      (FormalRV.QParam.elabAt shGadgets [] (F+1+21) env1
        (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a] MapExpr.idM))
      (Circ.seq
        (FormalRV.QParam.elabAt shGadgets [] (F+11+10) env1
          (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM))
        (FormalRV.QParam.elabAt shGadgets [] (F+21) env1
          (Circ.call "modMulConst"
            [GExpr.lit bits, GExpr.lit N, GExpr.lit ((N - ainv) % N)]
            MapExpr.idM)))).toGate? env2 [] = _
  exact toGate?_seq env2 [] _ _ _ _ (modMulConst_toGate bits N a (F+1) env1 env2)
    (toGate?_seq env2 [] _ _ _ _ (swapAccMult_toGate_gate bits (F+11) env1 env2)
      (modMulConst_toGate bits N ((N - ainv) % N) F env1 env2))

theorem modMulInPlace_straightLine (bits N a ainv F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+24) env1
      (Circ.call "modMulInPlace"
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)) = true := by
  show straightLine (Circ.seq _ (Circ.seq _ _)) = true
  exact straightLine_seq _ _ (modMulConst_straightLine bits N a (F+1) env1)
    (straightLine_seq _ _ (swapAccMult_straightLine bits (F+11) env1)
      (modMulConst_straightLine bits N ((N - ainv) % N) F env1))


/-! ### the `Gate`-arrow tower, CAPSTONE: `modMulMCP`'s parse IS `modmult_MCP_gate`

★★★ `Circ.toGate?` applies `gateShift` at its OWN `.embed` arm, so the `@ shift(bits)` block costs
nothing here — `toGate?_embed` is three lines and the offset comes out of the arrow itself.  This is
what made the Com-level transport unnecessary.

⚠ `gateShift` (`QParam/GateLang.lean:567`) and `Gate.shift` (`ModMult/ModMultDef.lean:84`) are
character-identical but SEPARATE defs, so they are not defeq at a symbolic gate —
`gateShift_eq_shift` is the five-line induction that joins them.  See
[[gate-wire-shift-exists-four-times]]: there is a THIRD copy (`shiftGate`) with the offset on the
right.

⚠ The embed passes fuel THROUGH: from an outer `F+27` the statements sit at `F+25`, `F+24`, `F+24`,
and the `modMulInPlace` call inside the embed is also at `F+24`. -/

/-- the corpus's `gateShift` and `Arithmetic`'s `Gate.shift` are the same function. -/
theorem gateShift_eq_shift (k : Nat) : ∀ g : Gate, gateShift k g = Gate.shift k g := by
  intro g; induction g with
  | I => rfl
  | X q => rfl
  | CX a b => rfl
  | CCX a b c => rfl
  | seq x y ihx ihy => show Gate.seq _ _ = _; rw [ihx, ihy]; rfl

theorem revSwapGateFold (n oA oB : Nat) : ∀ k,
    (List.range k).foldl
        (fun acc r => Gate.seq acc (qubit_swap (oA + r) (oB + (n-1-r)))) Gate.I
      = reverse_register_swap_aux n oA oB k := by
  intro k; induction k with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

theorem revRegSwap_toGate (n oA oB F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
        (Circ.call "revRegSwap" [GExpr.lit n, GExpr.lit oA, GExpr.lit oB]
          MapExpr.idM)).toGate? env2 []
      = some (reverse_register_swap n oA oB) := by
  show (FormalRV.QParam.unrollAsc
          (fun r => FormalRV.QParam.elabAt shGadgets [] (F+8) (("r", 0+r) :: env1)
            (Circ.call "qubitSwap"
              [GExpr.lit (oA + (0+r)), GExpr.lit (oB + (n-1-(0+r)))] MapExpr.idM))
          n).toGate? env2 [] = _
  rw [toGate?_unrollAsc env2 [] _ (fun r => qubit_swap (oA + r) (oB + (n-1-r)))
        (fun r => by simpa using qubitSwap_toGate (oA + (0+r)) (oB + (n-1-(0+r))) F _ env2) n,
      revSwapGateFold]
  rfl

theorem revRegSwap_straightLine (n oA oB F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
      (Circ.call "revRegSwap" [GExpr.lit n, GExpr.lit oA, GExpr.lit oB] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollAsc
          (fun r => FormalRV.QParam.elabAt shGadgets [] (F+8) (("r", 0+r) :: env1)
            (Circ.call "qubitSwap" _ MapExpr.idM)) n) = true
  exact straightLine_unrollAsc _ (fun r => qubitSwap_straightLine _ _ F _) n

theorem encodeAdapter_toGate (bits F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+11) env1
        (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)).toGate? env2 []
      = some (encode_to_mult_adapter bits) := by
  show (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
          (Circ.call "revRegSwap"
            [GExpr.lit bits, GExpr.lit 0, GExpr.lit (bits + (2 + (2*bits+1) + 0))]
            MapExpr.idM)).toGate? env2 [] = _
  rw [revRegSwap_toGate bits 0 (bits + (2 + (2*bits+1) + 0)) F env1 env2]
  rfl

theorem encodeAdapter_straightLine (bits F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+11) env1
      (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
          (Circ.call "revRegSwap"
            [GExpr.lit bits, GExpr.lit 0, GExpr.lit (bits + (2 + (2*bits+1) + 0))]
            MapExpr.idM)) = true
  exact revRegSwap_straightLine bits 0 (bits + (2 + (2*bits+1) + 0)) F env1


theorem toGate?_embed (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (b : Circ) (g : Gate)
    (h : b.toGate? env aenv = some g) :
    (Circ.embed o b).toGate? env aenv = some (gateShift (o.eval env aenv) g) := by
  show (match b.toGate? env aenv with
        | some g => some (gateShift (o.eval env aenv) g)
        | none => none) = _
  rw [h]

/-- ★★★★★★ **`modMulMCP`'s PARSE IS `modmult_MCP_gate`** — the `@ shift(bits)` included,
    because `Circ.toGate?` applies `gateShift` at its own `.embed` arm. -/
theorem modMulMCP_toGate (bits N a ainv F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+27) env1
      (Circ.call "modMulMCP"
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)).toGate? env2 []
      = some (modmult_MCP_gate bits N a ainv) := by
  show (Circ.seq
      (FormalRV.QParam.elabAt shGadgets [] (F+14+11) env1
        (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM))
      (Circ.seq
        (Circ.embed (GExpr.lit bits)
          (FormalRV.QParam.elabAt shGadgets [] (F+24) env1
            (Circ.call "modMulInPlace"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)))
        (FormalRV.QParam.elabAt shGadgets [] (F+13+11) env1
          (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)))).toGate? env2 [] = _
  rw [toGate?_seq env2 [] _ _ _ _ (encodeAdapter_toGate bits (F+14) env1 env2)
        (toGate?_seq env2 [] _ _ _ _
          (toGate?_embed env2 [] (GExpr.lit bits) _ _
            (modMulInPlace_toGate bits N a ainv F env1 env2))
          (encodeAdapter_toGate bits (F+13) env1 env2))]
  show some (Gate.seq _ (Gate.seq (gateShift bits _) _)) = _
  rw [gateShift_eq_shift]
  rfl


/-! ### ★★★★★★ **THE `modMulMCP` CHANNEL** — the `@ shift(bits)` statement, discharged

★ `straightLine` and `slFwd` both EXCLUDE `.embed`, so the body cannot go to
`straightLine_c_eval_pureOf` whole.  Split the three statements with §13's `c_eval_useq_basis` and
give the middle to `embed_c_eval_pureOf`, which is written for exactly that shape.  The two adapters
sit at offset 0 and are ordinary `gateCom`s.

⚠ `embed_c_eval_pureOf` uses ONE env for both the `toGate?` arrow and `toBaseCom`'s `venv`, so it
must be instantiated at `venv` — and then its `hg` wants `modMulInPlace_toGate … env venv`, the
elaboration env and the arrow env genuinely differing.
⚠ The embedded command cannot be NAMED as a `gateCom` (that is the transport this rail does not
have), so obtain it from `straightLine_lowers`' `isSome` and let `hC` determine `Cm`.
⚠ `Gate.shift_wellTyped` concludes at `off + dim`, so `bits + (3*bits+3) = 4*bits+3` — exactly the
block's declared width. -/

theorem revSwapFold_eq_gateCom (dim n oA oB : Nat) : ∀ k,
    (List.range k).foldl
        (fun acc r => Com.useq acc (swapCom dim (oA + r) (oB + (n-1-r)))) Com.cskip
      = gateCom dim (reverse_register_swap_aux n oA oB k) := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

theorem encodeAdapter_lower_gate (dim bits F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+11) env
        (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (encode_to_mult_adapter bits)) := by
  rw [encodeAdapter_lower_G dim bits F env venv,
      show (3*bits+3) = bits + (2 + (2*bits+1) + 0) from by omega,
      revSwapFold_eq_gateCom dim bits 0 (bits + (2 + (2*bits+1) + 0)) bits]
  rfl

/-- ★★★★★★ **THE CHANNEL** — `modMulMCP`'s lowering relabels basis states by
    `modmult_MCP_gate`.  The `@ shift(bits)` statement goes through `embed_c_eval_pureOf`;
    the two adapters are ordinary `gateCom`s at offset 0. -/
theorem modMulMCP_channel (dim bits N a ainv F : Nat) (env venv : List (String × Nat))
    (hd : 0 < dim) (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hdim : 4*bits+3 ≤ dim)
    (hwtA : Gate.WellTyped dim (encode_to_mult_adapter bits))
    (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt shGadgets [] (F+27) env
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm)
    (f : Nat → Bool) :
    c_eval Cm (pureOf dim f)
      = pureOf dim (Gate.applyNat (modmult_MCP_gate bits N a ainv) f) := by
  have hwtI : Gate.WellTyped dim (gateShift (0 + bits)
      (modmult_inplace_candidate bits N a ainv)) := by
    rw [gateShift_eq_shift, Nat.zero_add]
    refine gate_wellTyped_mono (dim := bits + (3*bits+3)) ?_ (by omega)
    exact Gate.shift_wellTyped
      (modmult_inplace_candidate_wellTyped_tight bits N a ainv (3*bits+3) hb1 (le_refl _))
  obtain ⟨e', he'⟩ : ∃ e', (FormalRV.QParam.elabAt shGadgets [] (F+24) env
      (Circ.call "modMulInPlace"
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)).toBaseCom [] dim venv (0 + bits) = some e' :=
    Option.isSome_iff_exists.mp
      (straightLine_lowers dim [] _ (modMulInPlace_straightLine bits N a ainv F env) venv
        (0 + bits) _ (modMulInPlace_toGate bits N a ainv F env venv))
  have hE : (Circ.embed (GExpr.lit bits)
      (FormalRV.QParam.elabAt shGadgets [] (F+24) env
        (Circ.call "modMulInPlace"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM))).toBaseCom [] dim venv 0 = some e' := he'
  have hCm : Cm = Com.useq (gateCom dim (encode_to_mult_adapter bits))
      (Com.useq e' (gateCom dim (encode_to_mult_adapter bits))) := by
    have hC' : (Circ.seq
        (FormalRV.QParam.elabAt shGadgets [] (F+14+11) env
          (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM))
        (Circ.seq
          (Circ.embed (GExpr.lit bits)
            (FormalRV.QParam.elabAt shGadgets [] (F+24) env
              (Circ.call "modMulInPlace"
                [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
                MapExpr.idM)))
          (FormalRV.QParam.elabAt shGadgets [] (F+13+11) env
            (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)))).toBaseCom
              [] dim venv 0 = some Cm := hC
    rw [toBaseCom_seq [] venv 0 _ _ _ _ (encodeAdapter_lower_gate dim bits (F+14) env venv)
          (toBaseCom_seq [] venv 0 _ _ _ _ hE
            (encodeAdapter_lower_gate dim bits (F+13) env venv))] at hC'
    exact (Option.some.inj hC').symm
  subst hCm
  rw [c_eval_useq_basis _ _ _ _ (fun g => c_eval_gateCom _ hwtA g)
        (fun g => c_eval_useq_basis _ _ _ _
          (fun h => FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.embed_c_eval_pureOf
            dim hd [] (GExpr.lit bits) _
            (modMulInPlace_straightLine bits N a ainv F env) venv 0 _
            (modMulInPlace_toGate bits N a ainv F env venv) hwtI _ hE h)
          (fun h => c_eval_gateCom _ hwtA h) g) f]
  show _ = pureOf dim (Gate.applyNat (Gate.seq _ (Gate.seq _ _)) f)
  simp only [Gate.applyNat_seq, gateShift_eq_shift, Nat.zero_add]
  rfl


/-! ## ★★★★★★ **THE `modMulMCP` ROW, CLOSED** — the LAST basis row of the corpus

★ `encodeDataZeroAnc n anc x = nat_to_funbool (n+anc) (x * 2^anc)` is BIG-ENDIAN, so at wire `q < n`
it reads `Nat.testBit x (n-1-q)` — which is exactly `testBit_revN`, i.e. the corpus's
`|rev(bits,u)⟩_q[0,bits)`.  The two encodings are the same function, and the `anc` never shows: above
`bits` every wire is `false` in both.  That is why the corpus's `4*bits+3` and the layer's
`3*bits+11` never had to be reconciled.

★ The row is an ASSEMBLY: `modMulMCP_channel` for the semantics, `modMulMCP_basisOf` for the
encoding, `mcpCells` for the per-cell obligation, and `modmult_MCP_gate_apply_encode` — which
already existed — for the mathematics `x ↦ (a*x) % N`.

⚠ The fuel is `F+(bits+2)`: `sh_rev_value` needs `F+(w+2)` for the `rev` application and `F+(w+1)`
for its arguments, so the row's `specTriple` runs at the higher one.
⚠ `refine ⟨?_, ?_⟩` BEFORE `simp only [huj]` — the driver's `act` reaches the goal as an unreduced
beta-redex `(fun c' => …) cc`, and `simp only` will not rewrite under it.  Splitting the conjunction
first forces the reduction. -/

theorem testBit_dm (x i : Nat) : Nat.testBit x i = decide (x / 2^i % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x / 2^i) with hb | hb <;> simp [hb]

theorem mcpEnc_at (bits anc x q : Nat) (hq : q < bits) :
    encodeDataZeroAnc bits anc x q = Nat.testBit x (bits - 1 - q) := by
  show decide ((x * 2^anc) / 2^(bits + anc - 1 - q) % 2 = 1) = _
  rw [show bits + anc - 1 - q = (bits - 1 - q) + anc from by omega, pow_add,
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos anc), testBit_dm]

theorem mcpEnc_off (bits anc x q : Nat) (hq : bits ≤ q) (h0 : 0 < anc) :
    encodeDataZeroAnc bits anc x q = false := by
  show decide ((x * 2^anc) / 2^(bits + anc - 1 - q) % 2 = 1) = false
  simp only [decide_eq_false_iff_not]
  have hdvd : 2^(bits + anc - 1 - q) ∣ 2^anc := pow_dvd_pow 2 (by omega)
  obtain ⟨c, hc⟩ := hdvd
  have hc2 : 2 ∣ c := by
    have h1 : 2^(bits + anc - 1 - q) * 2 ∣ 2^anc := by
      rw [← pow_succ]; exact pow_dvd_pow 2 (by omega)
    obtain ⟨e, he⟩ := h1
    refine ⟨e, ?_⟩
    have := hc.symm.trans he
    have hp : 0 < 2^(bits + anc - 1 - q) := Nat.two_pow_pos _
    exact Nat.eq_of_mul_eq_mul_left hp (by rw [this]; ring)
  rw [hc, ← Nat.mul_assoc, Nat.mul_comm x, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  obtain ⟨e, he⟩ := hc2
  rw [he, show x * (2 * e) = 2 * (x * e) from by ring, Nat.mul_mod_right]
  omega


abbrev mcpData : Band := Band.range Space.q (SExpr.lit 0) (SExpr.var "bits")
abbrev mcpZero : Band := Band.range Space.q (SExpr.var "bits")
  (((SExpr.lit 4).mul (SExpr.var "bits")).add (SExpr.lit 3))

abbrev mcpWv (val : SExpr) : Writer :=
  (Writer.ketE (SExpr.app "rev" [SExpr.var "bits", val]) mcpData).tensor
    (Writer.ketConst false mcpZero)

theorem modMulMCP_assumes :
    shModMulMCPReq.assumes = some { ket := Ket.w (mcpWv (SExpr.var "u")) } := rfl

theorem modMulMCP_ensures :
    shModMulMCPReq.ensures = some { ket := Ket.w (mcpWv
      (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))) } := rfl

theorem modMulMCP_binders : shModMulMCPReq.binders = [("u", some (SExpr.var "N"))] := rfl

theorem wires_mcpData (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c mcpData = strideWires 0 1 bits := by
  rw [wires_range_q de F c _ _ 0 bits (valN_lit _ _ _ _) hn]
  congr 1

theorem wires_mcpZero (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c mcpZero = strideWires bits 1 (3*bits+3) := by
  rw [wires_range_q de F c _ _ bits (4*bits+3) hn
        (valN_add _ _ _ _ _ (4*bits) 3 (valN_mul _ _ _ _ _ 4 bits (valN_lit _ _ _ _) hn)
          (valN_lit _ _ _ _))]
  congr 1; omega

theorem modMulMCP_basisOf (F : Nat) (c : Ctx) (bits jx : Nat) (val : SExpr)
    (hn : SExpr.evalF shDefs (F+(bits+1)) c (SExpr.var "bits") = (bits : ℂ))
    (hn2 : SExpr.evalF shDefs (F+(bits+2)) c (SExpr.var "bits") = (bits : ℂ))
    (hx : SExpr.evalF shDefs (F+(bits+1)) c val = (jx : ℂ))
    (hb1 : 1 ≤ bits) :
    basisOf shDefs (F+(bits+2)) c (mcpWv val) (fun _ => false)
      = encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) jx := by
  show (Band.wires shDefs (F+(bits+2)) c mcpZero).foldl (fun g q => setAt g q false)
        (writeBits (Band.wires shDefs (F+(bits+2)) c mcpData)
          (toN (SExpr.evalF shDefs (F+(bits+2)) c (SExpr.app "rev" [SExpr.var "bits", val])))
          (fun _ => false)) = _
  rw [wires_mcpData shDefs _ c bits hn2, wires_mcpZero shDefs _ c bits hn2,
      valN_toN (sh_rev_value F c (SExpr.var "bits") val bits jx hn hx)]
  funext q
  have hanc : 0 < sqir_modmult_rev_anc bits := by unfold sqir_modmult_rev_anc; omega
  by_cases hlo : q < bits
  · obtain ⟨j, hj, rfl⟩ : ∃ j, j < bits ∧ q = 0 + 1*j := ⟨q, hlo, by omega⟩
    rw [foldl_setAtC_notMem false _ _ (0 + 1*j) (by
          intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; omega),
        writeBits_stride_at 0 1 (revN bits jx) (by omega) bits _ j hj,
        testBit_revN bits jx j hj, mcpEnc_at bits _ jx (0 + 1*j) (by omega)]
    congr 1; omega
  · rw [Nat.not_lt] at hlo
    rw [mcpEnc_off bits _ jx q hlo hanc]
    by_cases hhi : q < 4*bits+3
    · exact foldl_setAtC_mem false _ _ q
        (show q ∈ strideWires bits 1 (3*bits+3) from
          List.mem_map.mpr ⟨q - bits, List.mem_range.mpr (by omega), by omega⟩)
    · rw [foldl_setAtC_notMem false _ _ q (by
            intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
            have := List.mem_range.mp hi; omega),
          writeBits_stride_off 0 1 (revN bits jx) bits _ q (by intro i hi; omega)]


theorem mcpCells (F : Nat) (c : Ctx) (dim bits jx : Nat) (val : SExpr)
    (hn : SExpr.evalF shDefs (F+(bits+1)) c (SExpr.var "bits") = (bits : ℂ))
    (hn2 : SExpr.evalF shDefs (F+(bits+2)) c (SExpr.var "bits") = (bits : ℂ))
    (hx : SExpr.evalF shDefs (F+(bits+1)) c val = (jx : ℂ))
    (hb1 : 1 ≤ bits) (hdim : 4*bits+3 ≤ dim) :
    ∀ p ∈ writerCells shDefs (F+(bits+2)) c (mcpWv val),
      p.1 < dim ∧ encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) jx p.1 = p.2 := by
  intro p hp
  have hanc : 0 < sqir_modmult_rev_anc bits := by unfold sqir_modmult_rev_anc; omega
  simp only [writerCells, List.mem_append,
    wires_mcpData shDefs _ c bits hn2, wires_mcpZero shDefs _ c bits hn2,
    valN_toN (sh_rev_value F c (SExpr.var "bits") val bits jx hn hx), List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 1 bits q hq
    refine ⟨by simp only [hqe]; omega, ?_⟩
    simp only [hqe]
    rw [mcpEnc_at bits _ jx (0 + 1*q.2) (by omega), testBit_revN bits jx q.2 hlt]
    congr 1; omega
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem bits 1 (3*bits+3) q hq
    exact ⟨by simp only [hqe]; omega,
      by simp only [hqe]; exact mcpEnc_off bits _ jx (bits + 1*q.2) (by omega) hanc⟩

set_option maxHeartbeats 4000000 in
theorem revRegSwap_wellTyped_tight (n oA oB dim : Nat)
    (hA : oA + n ≤ dim) (hB : oB + n ≤ dim) (hdisj : oA + n ≤ oB) (hn : 0 < n) :
    ∀ k, k ≤ n → Gate.WellTyped dim (reverse_register_swap_aux n oA oB k) := by
  intro k
  induction k with
  | zero => intro _; show 0 < dim; omega
  | succ m ih =>
      intro hk
      exact ⟨ih (by omega),
        qubit_swap_wellTyped dim _ _ (by omega) (by omega) (by omega)⟩

/-- ★★★ the adapter is well-typed at the corpus's OWN declared width. -/
theorem encode_to_mult_adapter_wellTyped_tight (bits dim : Nat)
    (hb1 : 1 ≤ bits) (hdim : 4*bits+3 ≤ dim) :
    Gate.WellTyped dim (encode_to_mult_adapter bits) := by
  show Gate.WellTyped dim (reverse_register_swap bits 0 (bits + mult_control_idx bits 0))
  have hmc : bits + mult_control_idx bits 0 = 3*bits+3 := by
    show bits + (2 + (2*bits + 1) + 0) = _; omega
  rw [hmc]
  exact revRegSwap_wellTyped_tight bits 0 (3*bits+3) dim (by omega) (by omega)
    (by omega) (by omega) bits (le_refl _)

/-- ⚠⚠ the row's `hC2` IS INHABITED — the corpus's `modMulMCP` really does lower. -/
theorem modMulMCP_lowers (dim bits N a ainv G : Nat) (env venv : List (String × Nat)) :
    ∃ Cm : BaseCom dim, (FormalRV.QParam.elabAt shGadgets [] (G+27) env
        (Circ.call "modMulMCP"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm := by
  obtain ⟨e', he'⟩ : ∃ e', (FormalRV.QParam.elabAt shGadgets [] (G+24) env
      (Circ.call "modMulInPlace"
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)).toBaseCom [] dim venv (0 + bits) = some e' :=
    Option.isSome_iff_exists.mp
      (FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_lowers dim [] _
        (modMulInPlace_straightLine bits N a ainv G env) venv (0 + bits) _
        (modMulInPlace_toGate bits N a ainv G env venv))
  exact ⟨_, toBaseCom_seq [] venv 0 _ _ _ _
    (encodeAdapter_lower_gate dim bits (G+14) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _ he'
      (encodeAdapter_lower_gate dim bits (G+13) env venv))⟩

/-- ★★★★★★ **THE `modMulMCP` ROW** — the last basis row of the corpus.

    ⚠ Unlike every other `_correct`, this one takes the LOWERING as a hypothesis rather than
    naming its command as a `gateCom`.  The middle statement sits under an `embed`, and the rail
    has no `toBaseCom` transport to a non-zero offset — `embed_c_eval_pureOf` gives its CHANNEL
    without ever naming its `Com`.  So `hC2` plays the role `_meets_its_spec` plays elsewhere, and
    there is no separate `_meets_its_spec` for this row. -/
theorem modMulMCP_correct (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hd : 0 < dim) (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1) (hdim : 4*bits+3 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+27) env
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shModMulMCPReq shDefs (F+(bits+2)) c dim Cm := by
  have hwtA : Gate.WellTyped dim (encode_to_mult_adapter bits) :=
    encode_to_mult_adapter_wellTyped_tight bits dim hb1 hdim
  refine specTriple_of_basis_relabel shModMulMCPReq shDefs (F+(bits+2)) c dim Cm _ _
    (fun c' => encodeDataZeroAnc bits (sqir_modmult_rev_anc bits)
      ((a * toN (SExpr.evalF shDefs (F+(bits+1)) c' (SExpr.var "u"))) % N))
    modMulMCP_assumes modMulMCP_ensures rfl rfl ?_
  rw [modMulMCP_binders]
  intro ju hju
  set cc := c.withVar "u" ((ju : Nat) : ℂ) with hccx
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hN : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "N") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  have ha : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "a") = (a : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hac)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < N := by
    rwa [valN_toN (valN_var _ _ _ _ N (by simpa [Ctx.lookupVar] using hNc))] at hju
  have hens : SExpr.evalF shDefs (F+(bits+1)) cc
      (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N")) = (((a*ju) % N : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ (a*ju) N (valN_mul _ _ _ _ _ a ju (ha _) (hu _)) (hN _) hN0
  have huj : toN (SExpr.evalF shDefs (F+(bits+1)) cc (SExpr.var "u")) = ju :=
    valN_toN (hu (F+(bits+1)))
  refine ⟨?_, ?_⟩
  · simp only [huj]
    exact mcpCells F cc dim bits ((a*ju) % N) _ (hn _) (hn _) hens hb1 hdim
  simp only [huj]
  rw [modMulMCP_basisOf F cc bits ju (SExpr.var "u") (hn _) (hn _) (hu _) hb1,
      modMulMCP_channel dim bits N a ainv G env venv hd hb1 hN0 h2N hdim hwtA Cm hC2,
      modmult_MCP_gate_apply_encode bits N a ainv ju hb1 hN0 (by omega) h2N hle hjuN hinv]

end GateArrow



/-- ⚠⚠ **ANTI-VACUITY.**  Every hypothesis of `modMulMCP_correct` is inhabited at a real setting:
    `bits=3, N=3, a=1, ainv=1` (so `(a*ainv) % N = 1`) at the block's declared `dim = 4*bits+3 = 15`,
    with `hC2` supplied by the corpus's OWN lowering via `modMulMCP_lowers`. -/
theorem modMulMCP_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((3 : Nat) : ℂ)) (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ))
    (hac : c.lookupVar "a" = ((1 : Nat) : ℂ)) :
    ∃ Cm : BaseCom 15, specTriple shModMulMCPReq shDefs (F+(3+2)) c 15 Cm := by
  obtain ⟨Cm, hCm⟩ := modMulMCP_lowers 15 3 3 1 1 0 [] []
  exact ⟨Cm, modMulMCP_correct F c 15 3 3 1 1 hnc hNc hac
    (by omega) (by omega) (by omega) (by norm_num) (by omega) (by norm_num) (by omega)
    0 [] [] Cm hCm⟩

/-! ## §N ★★★★★★ `nparH` — THE Σ ROW, AT **THIS** FILE'S BLOCK

⚠⚠ **`50_Shor.prog` AND `01_primer.prog` BOTH DECLARE `nparH`, AND THEY ARE DIFFERENT PARSES** —
this one binds `v`, the primer's binds `x` — over different `DefEnv`s.  `CorpusPrimer.nparH_correct`
therefore says NOTHING about this block, and for one day the survey claimed otherwise: closing the
primer's row made the corpus total jump by TWO (fixed by an `ALIAS` entry on 2026-08-23, which this
theorem now retires).

★ The driver is parametric in the binder name and lives in `BasisRail` §14d precisely so this row
is an instantiation and not a second copy of the proof. -/

theorem shNparH_binders : shNparHReq.binders = [] := rfl

theorem shNparH_assumes : shNparHReq.assumes
    = some { ket := .w (.ketConst false
        (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))) } := rfl

theorem shNparH_ensures : shNparHReq.ensures
    = some { ket := (Ket.sum "v" ((SExpr.lit 2).pow (SExpr.var "n"))
        (.smul ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          (.w (.ketE (.var "v")
            (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n"))))))) } := rfl

/-- ★★★ **`nparH`'s BODY IS `Ex1.hLayer`** here too — the same term the primer's is. -/
theorem shNparH_body :
    (shGadgets.find? (fun d => d.name == "nparH")).map GadgetDef.body
      = some (FormalRV.QParam.Ex1.hLayer "base" "n" "i") := rfl

theorem shNparH_lower (dim base n f : Nat) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt shGadgets [] (f + 2) [("base", base), ("n", n)]
          (FormalRV.QParam.Ex1.hLayer "base" "n" "i"))
        [("base", base), ("n", n)] 0
      = some (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  FormalRV.QParam.Ex1.hLayer_lowers shGadgets [] f dim [("base", base), ("n", n)]
    "base" "n" "i" (by decide) base n rfl rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.BQAlgo in
/-- ★★★★★★ **`50_Shor`'s `nparH` MEETS ITS SPEC.**  Rail §14d's driver, at this block. -/
theorem shNparH_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim base n : Nat)
    (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "v" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "v" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar "v" z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple shNparHReq de F c dim (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  BasisRail.specTriple_of_hband shNparHReq de F c dim "v" (.var "base") (.var "n") base n
    shNparH_binders shNparH_assumes shNparH_ensures hfit hB hH hbnd hS

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at `base = 0`, `n = 1`, `dim = 1`. -/
theorem shNparH_row_is_satisfiable (de : DefEnv) (F : Nat) :
    specTriple shNparHReq de F
      { vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } 1
      (FormalRV.QParam.Ex1.hBandCom 1 0 1) := by
  refine shNparH_correct de F _ 1 0 1 (by omega) ?_ ?_ ?_ ?_
  · intro z
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine valN_add _ _ _ _ _ 0 1 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · refine valN_toN ?_
    refine valN_pow _ _ _ _ _ 2 1 (valN_lit _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.lookupVar]
  · intro z
    set cc : Ctx :=
      ({ vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } : Ctx).withVar "v" z with hcc
    have hp : SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")) = ((2 ^ 1 : Nat) : ℂ) := by
      refine valN_pow _ _ _ _ _ 2 1 (valN_lit _ _ _ _) ?_
      refine valN_var _ _ _ _ _ ?_; rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
    rw [show SExpr.evalF de F cc ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          = SExpr.evalF de F cc (SExpr.lit 1)
            / SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
        from by conv_lhs => rw [SExpr.evalF]]
    rw [valN_lit,
        show SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
            = ((Real.sqrt (SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n"))).re : ℝ) : ℂ)
          from by conv_lhs => rw [SExpr.evalF],
        hp]
    norm_num

/-! ## §17 ★★★★★★ `measurePhase` — THE PHASE REGISTER IS MEASURED AND RELEASED

The gadget is `for 0 ≤ i < n: measure base+i ↦ c[cb+i]; when c[cb+i]: X(base+i)` — a measure-and-
fix-up band.  Its `ensures` is the bare writer `|0⟩_q[base, base+n)`, so
`Assertion.asWriter ensures = some _` and the row takes `specTriple`'s band-STABILISATION arm, not
the `dim`-wire density equality.  (`#eval`'d, not read off the gadget body: a block that MEASURES
can still be reachable — what decides it is the shape of the `ensures`.)

★ THE ROUTE, ALL BORROWED:
  * `FormalRV.Examples.Grover.Readout.ez_recordBandAt` releases wire `base + i` from a clean slot `cb + i`;
  * the input is clean at every `cb + i` because the `assumes` band is `q[base, base+n)` and
    `Ex1.bandAssign` is `false` off its own band;
  * `Meaning.satisfiesWriter_ketConst_of_support` turns the per-wire facts into the writer;
  * `Meaning.outer_conjTranspose` discharges Hermiticity of the input.
-/

section MeasurePhase

open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt)
open FormalRV.Examples.Grover.Readout (ez_recordBandAt)
open Matrix

/-! ### §17a THE PARSE PINS -/

/-- the parsed body of `measurePhase`, verbatim — pinned by `mp_is_the_parse`. -/
def mpLoop : Circ :=
  Circ.forRange "i" (.lit 0) (.var "n")
    (Circ.mzInto ((GExpr.var "base").add (.var "i")) ((GExpr.var "cb").add (.var "i")))

/-- ★★★ **THE BODY PIN — `mpLoop` IS WHAT THE FILE PARSES TO**, not a hand-built lookalike.
    ⚠ This is the guard that makes every theorem below about `50_Shor.prog`; a `.prog` edit that
    changed the loop would break HERE rather than silently proving the old circuit. -/
theorem mp_is_the_parse :
    (GadgetEnv.find shGadgets "measurePhase").map (·.body) = some mpLoop := rfl

theorem mp_params :
    (GadgetEnv.find shGadgets "measurePhase").map (·.params)
      = some ["n", "base", "rec", "cb"] := rfl

theorem mp_binders : shMeasurePhaseReq.binders
    = [("x", some ((SExpr.lit 2).pow (SExpr.var "n")))] := rfl

theorem mp_assumes : shMeasurePhaseReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))) } := rfl

theorem mp_ensures : shMeasurePhaseReq.ensures
    = some { ket := .w (.ketConst false
        (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))) } := rfl

/-- ★★★★★ **THE OBLIGATION, UNFOLDED — and this `rfl` IS the shape of the row.**

⚠ `show` cannot do this inline: the goal is `underBinders … [] c (fun c => match …)` and the
unifier will not simultaneously reduce the `underBinders` arm, unfold the `qparmspec_def`
constant and iota-reduce the two nested matches — measured, it fails with "not definitionally
equal" even when every subterm is written out in full.  Stating it as a top-level `rfl` hands the
work to the KERNEL, which does it without complaint, and leaves a READABLE statement of exactly
what `measurePhase`'s row demands. -/
theorem mp_obligation (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) :
    specTriple shMeasurePhaseReq de F c dim C
      = ∀ j : Nat, j < toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) →
          satisfiesWriter de F (c.withVar "x" ((j : Nat) : ℂ)) dim
            (Writer.ketConst false
              (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n"))))
            (c_eval C
              (Ket.toVec de F (c.withVar "x" ((j : Nat) : ℂ)) dim
                  (.w (.ketE (.var "x")
                    (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))))
                * (Ket.toVec de F (c.withVar "x" ((j : Nat) : ℂ)) dim
                  (.w (.ketE (.var "x")
                    (.range .q (.var "base")
                      ((SExpr.var "base").add (SExpr.var "n"))))))ᴴ)) := rfl

/-! ### §17b THE ROW -/

/-- ★★★★★★ **`50_Shor`'s `measurePhase` MEETS ITS SPEC** — every measured wire of the phase
register returns to `|0⟩`, at EVERY input value `x` the `assumes` can carry. -/
theorem measurePhase_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim n base rec cb g : Nat)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "x" (j : ℂ)) (SExpr.var "x")) = j)
    -- ★ THE `requires` CONJUNCTS, VERBATIM.  `hbr` is `base + n ≤ rec`, `hrc` is `rec + n ≤ cb`
    -- (the 32aff9d7 repair) and `hcd` is `cb + n ≤ dim`.  ⚠⚠ `hrc` IS LOAD-BEARING AND IS THE
    -- ONLY SOURCE OF THE BAND SEPARATION: `ez_recordBandAt`'s `hband` needs
    -- `base + a ≠ cb + b` for all `a, b < n`, i.e. `base + n ≤ cb`, and that is exactly
    -- `hbr` followed by `hrc`.  A proof that did not spend `hrc` would be proving a
    -- DIFFERENT block — the one whose spec was false before the repair.
    (hbr : base + n ≤ rec) (hrc : rec + n ≤ cb) (hcd : cb + n ≤ dim)
    (C : BaseCom dim)
    (hC : (elabAt shGadgets [] (g + 5)
              [("n", n), ("base", base), ("rec", rec), ("cb", cb)] mpLoop).toBaseCom
            [] dim [("n", n), ("base", base), ("rec", rec), ("cb", cb)] 0 = some C) :
    specTriple shMeasurePhaseReq de F c dim C := by
  rw [mp_obligation]
  intro j _hj
  set cx : Ctx := c.withVar "x" ((j : Nat) : ℂ) with hcx
  set BND : Band := .range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")) with hBND
  set gA : Nat → Bool := FormalRV.QParam.Ex1.bandAssign base n j with hgA
  have hwires : Band.wires de F cx BND = strideWires base 1 n := by
    rw [hBND, wires_range_q de F cx _ _ base (base + n) (hB _) (hH _)]
    congr 1
    omega
  -- ⚠ `hX` is stated at `c.withVar …`; `set` cannot fold it under its own binder, so refold once.
  have hXc : toN (SExpr.evalF de F cx (SExpr.var "x")) = j := by rw [hcx]; exact hX j
  -- the parsed `assumes` IS the basis state `bandAssign base n j`
  have hvec : Ket.toVec de F cx dim (.w (.ketE (.var "x") BND)) = f_to_vec dim gA := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf, hwires, hgA, hXc]
    exact writeBits_range_base base n j
  -- every record slot `cb + i` is CLEAN on the input: it lies off the `assumes` band.
  have hzin : ∀ i : Nat, i < n →
      ZeroAt dim (cb + i) (f_to_vec dim gA * (f_to_vec dim gA)ᴴ) := by
    intro i hi
    have hg : gA (cb + i) = false := by
      rw [hgA]
      simp only [FormalRV.QParam.Ex1.bandAssign]
      rw [if_neg (by omega : ¬(base ≤ cb + i ∧ cb + i < base + n))]
    have hv : BaseUCom.proj (cb + i) dim false * f_to_vec dim gA = f_to_vec dim gA := by
      rw [proj_false_on_f_to_vec dim (cb + i) (by omega) _, hg]
      simp
    show BaseUCom.proj (cb + i) dim false * _ = _
    rw [← Matrix.mul_assoc, hv]
  rw [hvec]
  refine satisfiesWriter_ketConst_of_support de F cx dim BND false C _
    (outer_conjTranspose _) (fun q hq => ?_)
  rw [hwires] at hq
  simp only [strideWires, List.mem_map, List.mem_range] at hq
  obtain ⟨i, hi, hqi⟩ := hq
  have hq0 : q = 0 + (base + i) := by omega
  subst hq0
  exact ez_recordBandAt (genv := shGadgets) (dim := dim) []
    [("n", n), ("base", base), ("rec", rec), ("cb", cb)]
    [("n", n), ("base", base), ("rec", rec), ("cb", cb)] g 0
    (.var "n") ((GExpr.var "base").add (.var "i")) ((GExpr.var "cb").add (.var "i")) base cb
    (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
    (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
    (fun a b ha _hb => by
      have : a < n := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using ha
      omega)
    i (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hi) C hC _ (hzin i hi)

/-! ### §17c THE LOWERING, SUPPLIED -/

/-- ★ the lowering at `n = 2, base = 1, rec = 3, cb = 5, dim = 8` — COMPUTED by `rfl`, not assumed.
    ⚠ Note the asymmetry, which is `toBaseCom`'s: the QUBIT index carries `off` (here `0`), the
    RECORD index does not.  That is why `base` had to live in the `GExpr` and not in `off`. -/
theorem mp_lower_2 :
    (elabAt shGadgets [] (0 + 5) [("n", 2), ("base", 1), ("rec", 3), ("cb", 5)] mpLoop).toBaseCom
        [] 8 [("n", 2), ("base", 1), ("rec", 3), ("cb", 5)] 0
      = some
        (Com.useq
          (Com.useq Com.cskip
            (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 5)) Com.cskip)
                      (Com.meas 5 (Com.embedU (BaseUCom.X 1)) Com.cskip)))
          (Com.useq (Com.meas 2 (Com.embedU (BaseUCom.X 6)) Com.cskip)
                    (Com.meas 6 (Com.embedU (BaseUCom.X 2)) Com.cskip))) := rfl

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at `n = 2, base = 1, rec = 3, cb = 5, dim = 8` — and the
lowering is SUPPLIED by `mp_lower_2`, not assumed, so this is a claim about the circuit the file
really parses to.

★ **WHY EACH COORDINATE IS NON-DEGENERATE**, since a witness at a degenerate point proves nothing:
  * `n = 2`, not `1`.  At `n = 1` BOTH preserver premises of `ez_unrollAsc_release`
    (`∀ j, i < j < m` and `∀ j < i`) are VACUOUSLY true, so a single-trip witness never exercises
    a preserver cell at all.  At `n = 2` trip 0 must survive trip 1 and trip 1 must not disturb
    trip 0's slot — both quantifiers have an inhabitant.
  * `base = 1`, not `0`.  The base is the whole reason `ez_recordBandAt` exists; at `base = 0` the
    based form collapses to the old `ez_recordBand` and the generalisation is untested.
  * `rec = 3` and `cb = 5` make BOTH separations TIGHT — `base + n = 3 = rec` and
    `rec + n = 5 = cb` — so neither conjunct has slack to hide behind.
  * `dim = 8 > cb + n = 7`, so the projector is not at the last wire. -/
theorem measurePhase_row_is_satisfiable (de : DefEnv) (F : Nat) :
    ∃ C : BaseCom 8,
      (elabAt shGadgets [] (0 + 5) [("n", 2), ("base", 1), ("rec", 3), ("cb", 5)] mpLoop).toBaseCom
          [] 8 [("n", 2), ("base", 1), ("rec", 3), ("cb", 5)] 0 = some C
      ∧ specTriple shMeasurePhaseReq de F
          { vars := [("base", ((1 : Nat) : ℂ)), ("n", ((2 : Nat) : ℂ))] } 8 C := by
  refine ⟨_, mp_lower_2,
    measurePhase_correct de F _ 8 2 1 3 5 0 ?_ ?_ ?_ (by omega) (by omega) (by omega) _
      mp_lower_2⟩
  · intro z
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine valN_add _ _ _ _ _ 1 2 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · intro j
    refine valN_toN ?_
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]

#print axioms measurePhase_correct
#print axioms measurePhase_row_is_satisfiable

end MeasurePhase


/-! # §Q  `qftInv` — the corpus circuit meets its OWN `ensures`, directly.

⚠ A previous session recorded this row as STRUCTURALLY BLOCKED on the claim that the corpus term
is the wire-MIRROR of `ExH.iqftLadder` and nothing proves relabelling preserves semantics.  That
is a fact about ONE PROOF ROUTE, not about the row: the relabel congruence is never used below.

These `open`s are placed HERE so the 8000 lines above are unaffected. -/

open Matrix FormalRV.BQAlgo

namespace QftInv

/-! ## §Q.1 THE LOWERED CIRCUIT — an ASCENDING fold, the shape `toBaseCom_unrollAsc` emits -/

/-- The ascending `useq`-fold over `List.range n`, i.e. what a `for` lowers to. -/
noncomputable def ascCom {dim : Nat} (cell : Nat → BaseCom dim) (n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip

theorem ascCom_zero {dim : Nat} (cell : Nat → BaseCom dim) : ascCom cell 0 = Com.cskip := rfl

theorem ascCom_succ {dim : Nat} (cell : Nat → BaseCom dim) (m : Nat) :
    ascCom cell (m + 1) = Com.useq (ascCom cell m) (cell m) := by
  simp only [ascCom, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- one rung: `ctrl base+s : Rz(base+i, i-s)`. -/
noncomputable def rungCell (dim base i : Nat) (s : Nat) : BaseCom dim :=
  Com.embedU (BaseUCom.controlled_Rz (base + s) (base + i) (-(Real.pi / (2 : ℝ) ^ (i - s))))

/-- stage `i`: the rung chain then `H (base+i)`. -/
noncomputable def stageCom (dim base i : Nat) : BaseCom dim :=
  Com.useq (ascCom (rungCell dim base i) i) (Com.embedU (BaseUCom.H (base + i)))

/-- the three-CNOT swap cell, as the corpus already names it. -/
noncomputable def swp (dim A B : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT A B))
    (Com.useq (Com.embedU (BaseUCom.CNOT B A)) (Com.embedU (BaseUCom.CNOT A B)))

/-- the whole gadget: the ladder, then the reversing swap layer. -/
noncomputable def qftInvCom (dim base n : Nat) : BaseCom dim :=
  Com.useq (ascCom (stageCom dim base) n)
    (ascCom (fun k => swp dim (base + k) (base + n - 1 - k)) (n / 2))

/-! ### the lowering, piece by piece -/

theorem rung_lower (dim base i : Nat) (venv : VarEnv) (m : Nat) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.unrollAsc
          (fun j => Circ.ctrl (.lit (base + j)) (Circ.Rz (.lit (base + i)) (.lit (i - j)))) m)
        venv 0
      = some (ascCom (rungCell dim base i) m) := by
  refine toBaseCom_unrollAsc [] dim venv 0
    (fun j => Circ.ctrl (.lit (base + j)) (Circ.Rz (.lit (base + i)) (.lit (i - j))))
    (rungCell dim base i) (fun k => ?_) m
  rw [show Circ.toBaseCom [] dim
        (Circ.ctrl (.lit (base + k)) (Circ.Rz (.lit (base + i)) (.lit (i - k)))) venv 0
      = some (Com.embedU (BaseUCom.controlled_Rz (0 + (base + k)) (0 + (base + i))
          (-(Real.pi / (2 : ℝ) ^ (i - k))))) from rfl]
  simp only [Nat.zero_add, rungCell]

/-- ★ THE PARSED BODY, WRITTEN OUT — `#eval`'d off `shGadgets`, not guessed. -/
def qftInvBody : Circ :=
  Circ.seq
    (Circ.forRange "i" (.lit 0) (.var "n")
      (Circ.seq
        (Circ.forRange "s" (.lit 0) (.var "i")
          (Circ.ctrl (.add (.var "base") (.var "s"))
            (Circ.Rz (.add (.var "base") (.var "i")) (.sub (.var "i") (.var "s")))))
        (Circ.H (.add (.var "base") (.var "i")))))
    (Circ.forRange "i" (.lit 0) (.div (.var "n") (.lit 2))
      (Circ.call "swapW"
        [.add (.var "base") (.var "i"),
         .sub (.sub (.add (.var "base") (.var "n")) (.lit 1)) (.var "i")]
        (MapExpr.gen (.var "#i"))))

theorem shQftInv_body :
    (shGadgets.find? (fun d => d.name == "qftInv")).map GadgetDef.body = some qftInvBody := rfl

theorem shQftInv_params :
    (shGadgets.find? (fun d => d.name == "qftInv")).map GadgetDef.params = some ["n", "base"] := rfl

theorem stage_lower (dim base n k F : Nat) (venv : VarEnv) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt shGadgets [] (F + 6) (("i", k) :: [("n", n), ("base", base)])
          (Circ.seq
            (Circ.forRange "s" (.lit 0) (.var "i")
              (Circ.ctrl (.add (.var "base") (.var "s"))
                (Circ.Rz (.add (.var "base") (.var "i")) (.sub (.var "i") (.var "s")))))
            (Circ.H (.add (.var "base") (.var "i")))))
        venv 0
      = some (stageCom dim base k) := by
  show Circ.toBaseCom [] dim
      (Circ.seq
        (FormalRV.QParam.unrollAsc
          (fun j => Circ.ctrl (.lit (base + (0 + j)))
            (Circ.Rz (.lit (base + k)) (.lit (k - (0 + j))))) k)
        (Circ.H (.lit (base + k)))) venv 0 = _
  simp only [Nat.zero_add]
  show (match Circ.toBaseCom [] dim _ venv 0, Circ.toBaseCom [] dim _ venv 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [rung_lower dim base k venv k]
  show (match (some (Com.embedU (BaseUCom.H (0 + (base + k)))) : Option (BaseCom dim)) with
        | some y => some (Com.useq (ascCom (rungCell dim base k) k) y) | _ => none) = _
  simp only [Nat.zero_add, stageCom]

theorem swapcell_lower (dim base n k F : Nat) (venv : VarEnv) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt shGadgets [] (F + 6) (("i", k) :: [("n", n), ("base", base)])
          (Circ.call "swapW"
            [.add (.var "base") (.var "i"),
             .sub (.sub (.add (.var "base") (.var "n")) (.lit 1)) (.var "i")]
            (MapExpr.gen (.var "#i"))))
        venv 0
      = some (swp dim (base + k) (base + n - 1 - k)) := by
  show some (Com.useq (Com.embedU (BaseUCom.CNOT (0 + (base + k)) (0 + (base + n - 1 - k))))
             (Com.useq (Com.embedU (BaseUCom.CNOT (0 + (base + n - 1 - k)) (0 + (base + k))))
               (Com.embedU (BaseUCom.CNOT (0 + (base + k)) (0 + (base + n - 1 - k)))))) = _
  simp only [Nat.zero_add, swp]

theorem qftInv_lower (dim base n F : Nat) (venv : VarEnv) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt shGadgets [] (F + 8) [("n", n), ("base", base)] qftInvBody)
        venv 0
      = some (qftInvCom dim base n) := by
  show (match Circ.toBaseCom [] dim
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt shGadgets [] (F + 6)
                (("i", 0 + k) :: [("n", n), ("base", base)])
                (Circ.seq
                  (Circ.forRange "s" (.lit 0) (.var "i")
                    (Circ.ctrl (.add (.var "base") (.var "s"))
                      (Circ.Rz (.add (.var "base") (.var "i")) (.sub (.var "i") (.var "s")))))
                  (Circ.H (.add (.var "base") (.var "i"))))) n) venv 0,
          Circ.toBaseCom [] dim
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt shGadgets [] (F + 6)
                (("i", 0 + k) :: [("n", n), ("base", base)])
                (Circ.call "swapW"
                  [.add (.var "base") (.var "i"),
                   .sub (.sub (.add (.var "base") (.var "n")) (.lit 1)) (.var "i")]
                  (MapExpr.gen (.var "#i")))) (n / 2)) venv 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [toBaseCom_unrollAsc [] dim venv 0 _ (stageCom dim base)
        (fun k => by simpa using stage_lower dim base n (0 + k) F venv) n,
      toBaseCom_unrollAsc [] dim venv 0 _ (fun k => swp dim (base + k) (base + n - 1 - k))
        (fun k => by simpa using swapcell_lower dim base n (0 + k) F venv) (n / 2)]
  rfl

/-! ## §Q.2 THE PHASE PRIMITIVE — `ph a m = e^{-2πi·a/2^m}` -/

noncomputable def ph (a m : Nat) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ) / ((2 : ℂ) ^ m))

theorem ph_zero (m : Nat) : ph 0 m = 1 := by
  simp [ph]

theorem ph_add (a b m : Nat) : ph (a + b) m = ph a m * ph b m := by
  rw [ph, ph, ph, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `e^{-2πi·c} = 1`: a whole number of turns. -/
theorem ph_turn (c m : Nat) : ph (2 ^ m * c) m = 1 := by
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [ph]
  have : -(2 * (Real.pi : ℂ) * Complex.I) * ((2 ^ m * c : Nat) : ℂ) / ((2 : ℂ) ^ m)
      = ((-(c : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem ph_shift (a c m : Nat) : ph (a + 2 ^ m * c) m = ph a m := by
  rw [ph_add, ph_turn, mul_one]

/-- one level down: `e^{-2πi·2a/2^{m+1}} = e^{-2πi·a/2^m}`. -/
theorem ph_double (a m : Nat) : ph (2 * a) (m + 1) = ph a m := by
  rw [ph, ph]
  congr 1
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  field_simp
  ring

/-! ## §Q.3 THE MATRICES, AND `c_eval` AS A CONJUGATION -/

noncomputable def ascMat {dim : Nat} (cell : Nat → Square dim) : Nat → Square dim
  | 0 => 1
  | m + 1 => cell m * ascMat cell m

theorem ascMat_zero {dim : Nat} (cell : Nat → Square dim) : ascMat cell 0 = 1 := rfl

theorem ascMat_succ {dim : Nat} (cell : Nat → Square dim) (m : Nat) :
    ascMat cell (m + 1) = cell m * ascMat cell m := rfl

theorem c_eval_ascCom {dim : Nat} (com : Nat → BaseCom dim) (mat : Nat → Square dim)
    (h : ∀ (k : Nat) (ρ : DensityMat dim), c_eval (com k) ρ = mat k * ρ * (mat k)ᴴ) :
    ∀ (m : Nat) (ρ : DensityMat dim),
      c_eval (ascCom com m) ρ = ascMat mat m * ρ * (ascMat mat m)ᴴ := by
  intro m
  induction m with
  | zero =>
      intro ρ
      show ρ = (1 : Square dim) * ρ * (1 : Square dim)ᴴ
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
      intro ρ
      rw [ascCom_succ]
      show c_eval (com k) (c_eval (ascCom com k) ρ) = _
      rw [h, ih, ascMat_succ, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- the matrix of a `Com.embedU` cell. -/
theorem c_eval_embedU_conj {dim : Nat} (U : BaseUCom dim) (ρ : DensityMat dim) :
    c_eval (Com.embedU U) ρ = uc_eval U * ρ * (uc_eval U)ᴴ := c_eval_embedU U ρ

noncomputable def rungMat (dim base i : Nat) (s : Nat) : Square dim :=
  uc_eval (BaseUCom.controlled_Rz (base + s) (base + i) (-(Real.pi / (2 : ℝ) ^ (i - s))))

noncomputable def stageMat (dim base i : Nat) : Square dim :=
  uc_eval (BaseUCom.H (base + i) : BaseUCom dim) * ascMat (rungMat dim base i) i

noncomputable def swpMat (dim A B : Nat) : Square dim :=
  uc_eval (BaseUCom.CNOT A B : BaseUCom dim)
    * (uc_eval (BaseUCom.CNOT B A : BaseUCom dim) * uc_eval (BaseUCom.CNOT A B : BaseUCom dim))

noncomputable def qftInvMat (dim base n : Nat) : Square dim :=
  ascMat (fun k => swpMat dim (base + k) (base + n - 1 - k)) (n / 2)
    * ascMat (stageMat dim base) n

theorem c_eval_stageCom (dim base i : Nat) (ρ : DensityMat dim) :
    c_eval (stageCom dim base i) ρ = stageMat dim base i * ρ * (stageMat dim base i)ᴴ := by
  show c_eval (Com.embedU (BaseUCom.H (base + i)))
      (c_eval (ascCom (rungCell dim base i) i) ρ) = _
  rw [c_eval_embedU_conj,
      c_eval_ascCom (rungCell dim base i) (rungMat dim base i)
        (fun k σ => c_eval_embedU_conj _ σ) i ρ,
      stageMat, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem c_eval_swp (dim A B : Nat) (ρ : DensityMat dim) :
    c_eval (swp dim A B) ρ = swpMat dim A B * ρ * (swpMat dim A B)ᴴ := by
  show c_eval (Com.useq (Com.embedU (BaseUCom.CNOT B A)) (Com.embedU (BaseUCom.CNOT A B)))
      (c_eval (Com.embedU (BaseUCom.CNOT A B)) ρ) = _
  show c_eval (Com.embedU (BaseUCom.CNOT A B))
      (c_eval (Com.embedU (BaseUCom.CNOT B A))
        (c_eval (Com.embedU (BaseUCom.CNOT A B)) ρ)) = _
  rw [c_eval_embedU_conj, c_eval_embedU_conj, c_eval_embedU_conj, swpMat,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem c_eval_qftInvCom (dim base n : Nat) (ρ : DensityMat dim) :
    c_eval (qftInvCom dim base n) ρ
      = qftInvMat dim base n * ρ * (qftInvMat dim base n)ᴴ := by
  show c_eval (ascCom (fun k => swp dim (base + k) (base + n - 1 - k)) (n / 2))
      (c_eval (ascCom (stageCom dim base) n) ρ) = _
  rw [c_eval_ascCom (stageCom dim base) (stageMat dim base) (c_eval_stageCom dim base) n ρ,
      c_eval_ascCom (fun k => swp dim (base + k) (base + n - 1 - k))
        (fun k => swpMat dim (base + k) (base + n - 1 - k))
        (fun k σ => c_eval_swp dim _ _ σ) (n / 2),
      qftInvMat, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ## §Q.4 THE BIT CALCULUS OF A BAND VALUE `y + 2^i * W` -/

theorem tb_lo (y W i t : Nat) (h : t < i) :
    Nat.testBit (y + 2 ^ i * W) t = Nat.testBit y t := by
  have hpow : (2 : Nat) ^ i * W = 2 ^ t * (2 ^ (i - t) * W) := by
    rw [← Nat.mul_assoc, ← pow_add]
    congr 2
    omega
  obtain ⟨d, hd⟩ : ∃ d, i - t = d + 1 := ⟨i - t - 1, by omega⟩
  have h2 : (2 : Nat) ^ (i - t) * W = 2 * (2 ^ d * W) := by
    rw [hd, pow_succ]
    ring
  have key : (y + 2 ^ i * W) / 2 ^ t % 2 = y / 2 ^ t % 2 := by
    rw [hpow, Nat.add_mul_div_left _ _ (show 0 < (2:Nat) ^ t by positivity), h2,
        Nat.add_mul_mod_self_left]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, key]

theorem tb_hi (y W i u : Nat) (hy : y < 2 ^ i) :
    Nat.testBit (y + 2 ^ i * W) (i + u) = Nat.testBit W u := by
  have key : (y + 2 ^ i * W) / 2 ^ (i + u) % 2 = W / 2 ^ u % 2 := by
    rw [pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (show 0 < (2:Nat) ^ i by positivity),
        Nat.div_eq_of_lt hy, Nat.zero_add]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, key]

theorem mod_two_pow_succ (V m : Nat) :
    V % 2 ^ (m + 1) = V % 2 ^ m + (if Nat.testBit V m then 2 ^ m else 0) := by
  have hp : 0 < 2 ^ m := by positivity
  have hrlt : V % 2 ^ m < 2 ^ m := Nat.mod_lt _ hp
  have hq2 : V / 2 ^ m = 2 * (V / 2 ^ m / 2) + V / 2 ^ m % 2 :=
    (Nat.div_add_mod (V / 2 ^ m) 2).symm
  have hbit : Nat.testBit V m = decide (V / 2 ^ m % 2 = 1) :=
    Nat.testBit_eq_decide_div_mod_eq
  have hmm : V / 2 ^ m % 2 = 0 ∨ V / 2 ^ m % 2 = 1 := by omega
  have hA : 2 ^ m * (V / 2 ^ m % 2) + V % 2 ^ m < 2 ^ (m + 1) := by
    have h2 : (2 : Nat) ^ (m + 1) = 2 ^ m * 2 := by ring
    rcases hmm with h | h <;> rw [h, h2] <;> omega
  have hsplit : V = (2 ^ m * (V / 2 ^ m % 2) + V % 2 ^ m) + 2 ^ (m + 1) * (V / 2 ^ m / 2) := by
    conv_lhs => rw [← Nat.div_add_mod V (2 ^ m)]
    conv_lhs => rw [hq2]
    ring
  conv_lhs => rw [hsplit]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA, hbit]
  rcases hmm with h | h
  · rw [h]; simp
  · rw [h]; simp; omega

/-- the band assignment reads bit `j` of its value on wire `base + j`. -/
theorem bandAssign_at (base n v j : Nat) (hj : j < n) :
    FormalRV.QParam.Ex1.bandAssign base n v (base + j) = Nat.testBit v j := by
  simp only [FormalRV.QParam.Ex1.bandAssign]
  rw [if_pos (by omega), show base + j - base = j from by omega]

theorem bandAssign_off (base n v w : Nat) (hw : ¬ (base ≤ w ∧ w < base + n)) :
    FormalRV.QParam.Ex1.bandAssign base n v w = false := by
  simp only [FormalRV.QParam.Ex1.bandAssign]
  rw [if_neg hw]

/-- writing one wire of a band IS writing one bit of its value. -/
theorem update_bandAssign (base n i : Nat) (hin : i < n) (b : Bool) (u v : Nat)
    (h : ∀ t, t < n → Nat.testBit v t = if t = i then b else Nat.testBit u t) :
    update (FormalRV.QParam.Ex1.bandAssign base n u) (base + i) b
      = FormalRV.QParam.Ex1.bandAssign base n v := by
  funext w
  by_cases hw : base ≤ w ∧ w < base + n
  · obtain ⟨h1, h2⟩ := hw
    have hj : w = base + (w - base) := by omega
    have hjn : w - base < n := by omega
    rw [hj, bandAssign_at base n v _ hjn, h _ hjn]
    by_cases he : w - base = i
    · rw [if_pos he, he, update_eq]
    · rw [if_neg he, update_neq _ _ _ _ (by omega), bandAssign_at base n u _ hjn]
  · rw [update_neq _ _ _ _ (by omega), bandAssign_off base n u w hw,
        bandAssign_off base n v w hw]

/-! ## §Q.5 THE RUNG CHAIN IS ONE PHASE -/

noncomputable def bket (dim base n v : Nat) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  f_to_vec dim (FormalRV.QParam.Ex1.bandAssign base n v)

/-- `0`/`1` as a natural number. -/
def bnat (b : Bool) : Nat := if b then 1 else 0

/-- the rung angle IS `ph (2^s) (i+1)`. -/
theorem exp_rung (i s : Nat) (h : s ≤ i) :
    Complex.exp (((-(Real.pi / (2 : ℝ) ^ (i - s)) : ℝ) : ℂ) * Complex.I) = ph (2 ^ s) (i + 1) := by
  rw [ph]
  congr 1
  have hi : i + 1 - s = (i - s) + 1 := by omega
  have h2 : ((2 : ℂ) ^ i * 2) ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero
  have hs : ((2 : ℂ) ^ s) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsplit : ((2 : ℂ) ^ i) = 2 ^ s * 2 ^ (i - s) := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  rw [pow_succ, hsplit]
  have hd : ((2 : ℂ) ^ (i - s)) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-! ### ★★★★★★ THE BAND KET OVER A GENERAL BACKGROUND

⚠⚠ **A GADGET ROW IS ABOUT A ZERO BACKGROUND, AND THAT IS A SPEC-DESIGN CHOICE, NOT A LAW.**
`Assertion.toVec` denotes from `(fun _ => false)`, so `bket dim base n v` — the state every `_acts`
theorem below is stated over — pins every wire OUTSIDE the band to `|0⟩`.  That is exactly right for
`qftInv` standing alone and exactly wrong inside `50_Shor.prog`, where the layer meets a register
whose DATA band already holds `a^x mod N`.

★ THE FIX IS TO STATE THE ROW PARAMETRICALLY IN WHAT IT CARRIES, the same discipline the corpus
already uses for a gadget's own operands (`adder`'s `∀`).  `bket` is then the `bg = fun _ => false`
instance (`bketOver_false`) — one proof, two readings, no duplication.

⚠ The overlay is `Ex1W.bandOverW`, the ONE canonical wire-family overlay; this file deliberately
does not introduce a contiguous spelling of its own (`WorkBand.bandOver` is that spelling, and it
lives ABOVE this file in the import order). -/

/-- the band ket over a general background. -/
noncomputable def bketOver (bg : Nat → Bool) (dim base n v : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  f_to_vec dim (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n v)

/-- ★ `bket` IS the zero-background instance. -/
theorem bketOver_false (dim base n v : Nat) :
    bketOver (fun _ => false) dim base n v = bket dim base n v := by
  rw [bketOver, bket, FormalRV.QParam.Ex1W.bandOverW_false,
      ← FormalRV.QParam.Ex1.bandAssign_eq_bandAssignW]

/-- the on-band read, background-independent — the only thing the `_acts` proofs use. -/
theorem bandOverW_band_at (bg : Nat → Bool) (base n v j : Nat) (hj : j < n) :
    FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n v (base + j) = Nat.testBit v j :=
  FormalRV.QParam.Ex1W.bandOverW_at bg (fun i => base + i) v n j hj
    (fun a b _ _ h => Nat.add_left_cancel h)

/-- ★★★★★ **THE RUNG CHAIN, OVER ANY BACKGROUND.**  The leaf
    (`controlled_Rz_acts_on_basis_correct`) was ALREADY stated for an arbitrary basis function; only
    the two band reads were specialised, and they are background-independent. -/
theorem rung_acts_over (dim base n i : Nat) (bg : Nat → Bool)
    (hbn : base + n ≤ dim) (hin : i < n) (V : Nat) :
    ∀ m, m ≤ i →
      ascMat (rungMat dim base i) m * bketOver bg dim base n V
        = ph (bnat (Nat.testBit V i) * (V % 2 ^ m)) (i + 1) • bketOver bg dim base n V := by
  intro m
  induction m with
  | zero =>
      intro _
      rw [ascMat_zero, Matrix.one_mul, pow_zero, Nat.mod_one, Nat.mul_zero, ph_zero, one_smul]
  | succ k ih =>
      intro hk
      rw [ascMat_succ, Matrix.mul_assoc, ih (by omega), Matrix.mul_smul]
      have hmd : base + k < dim := by omega
      have hid : base + i < dim := by omega
      have hne : base + k ≠ base + i := by omega
      have hcell : rungMat dim base i k * bketOver bg dim base n V
          = (if FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n V (base + k) = true
                ∧ FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n V (base + i) = true
              then ph (2 ^ k) (i + 1) else 1) • bketOver bg dim base n V := by
        show uc_eval (FormalRV.SQIRPort.controlled_Rz (base + k) (base + i)
              (-(Real.pi / (2 : ℝ) ^ (i - k))) : BaseUCom dim) * bketOver bg dim base n V = _
        rw [bketOver, FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim (base + k)
              (base + i) hmd hid hne _ _, exp_rung i k (by omega)]
      rw [hcell, smul_smul,
          bandOverW_band_at bg base n V k (by omega), bandOverW_band_at bg base n V i (by omega),
          mod_two_pow_succ V k]
      congr 1
      cases hbi : Nat.testBit V i <;> cases hbk : Nat.testBit V k <;>
        simp [bnat, ph_zero, ph_add]

/-- ★ the zero-background reading, an INSTANCE of `rung_acts_over` — kept so the two cannot
    drift, and so nothing downstream of it changes. -/
theorem rung_acts (dim base n i : Nat) (hbn : base + n ≤ dim) (hin : i < n) (V : Nat) :
    ∀ m, m ≤ i →
      ascMat (rungMat dim base i) m * bket dim base n V
        = ph (bnat (Nat.testBit V i) * (V % 2 ^ m)) (i + 1) • bket dim base n V := by
  intro m hm
  rw [← bketOver_false dim base n V]
  exact rung_acts_over dim base n i (fun _ => false) hbn hin V m hm

/-! ## §Q.6 ONE STAGE — the rung phase, then the Hadamard split -/

theorem tb_div_two (W u : Nat) : Nat.testBit (W / 2) u = Nat.testBit W (u + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_div_eq_div_mul, show (2 : Nat) * 2 ^ u = 2 ^ (u + 1) from by ring]

theorem tb_band (y W i t : Nat) (hy : y < 2 ^ i) :
    Nat.testBit (y + 2 ^ i * W) t
      = if t < i then Nat.testBit y t else Nat.testBit W (t - i) := by
  by_cases h : t < i
  · rw [if_pos h, tb_lo y W i t h]
  · rw [if_neg h, show t = i + (t - i) from by omega, tb_hi y W i _ hy]
    congr 1
    omega

theorem ph_half (i : Nat) : ph (2 ^ i) (i + 1) = -1 := by
  rw [ph]
  have hpi : -(2 * (Real.pi : ℂ) * Complex.I) * ((2 ^ i : Nat) : ℂ) / ((2 : ℂ) ^ (i + 1))
      = -((Real.pi : ℂ) * Complex.I) := by
    have h2 : ((2 : ℂ) ^ i) ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    rw [pow_succ]
    field_simp
  rw [hpi, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem sign_ph (b : Bool) (i : Nat) : (if b then (-1 : ℂ) else 1) = ph (bnat b * 2 ^ i) (i + 1) := by
  cases b
  · simp [bnat, ph_zero]
  · simp [bnat, ph_half]

/-- the band-write, over any background — off the band both sides ARE the background. -/
theorem update_bandOverW (bg : Nat → Bool) (base n i : Nat) (hin : i < n) (b : Bool) (u v : Nat)
    (h : ∀ t, t < n → Nat.testBit v t = if t = i then b else Nat.testBit u t) :
    update (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n u) (base + i) b
      = FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n v := by
  funext w
  by_cases hw : base ≤ w ∧ w < base + n
  · obtain ⟨h1, h2⟩ := hw
    have hj : w = base + (w - base) := by omega
    have hjn : w - base < n := by omega
    rw [hj, bandOverW_band_at bg base n v _ hjn, h _ hjn]
    by_cases he : w - base = i
    · rw [if_pos he, he, update_eq]
    · rw [if_neg he, update_neq _ _ _ _ (by omega), bandOverW_band_at bg base n u _ hjn]
  · -- ⚠ `omega` cannot see through `¬(a ≤ w ∧ w < b)` inside the lambda; push it first.
    simp only [not_and_or, not_le, not_lt] at hw
    rw [update_neq _ _ _ _ (by omega),
        FormalRV.QParam.Ex1W.bandOverW_off bg (fun i => base + i) u n w
          (fun t ht => by show w ≠ base + t; omega),
        FormalRV.QParam.Ex1W.bandOverW_off bg (fun i => base + i) v n w
          (fun t ht => by show w ≠ base + t; omega)]

theorem stage_step_over (dim base n i : Nat) (bg : Nat → Bool)
    (hbn : base + n ≤ dim) (hin : i < n)
    (y W : Nat) (hy : y < 2 ^ i) :
    stageMat dim base i * bketOver bg dim base n (y + 2 ^ i * W)
      = ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1))
          • bketOver bg dim base n (y + 2 ^ (i + 1) * (W / 2))
        + ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1)
            * ph (bnat (Nat.testBit W 0) * 2 ^ i) (i + 1))
          • bketOver bg dim base n ((2 ^ i + y) + 2 ^ (i + 1) * (W / 2)) := by
  have hylt : y < 2 ^ (i + 1) := by
    have : (2 : Nat) ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hylt2 : 2 ^ i + y < 2 ^ (i + 1) := by
    have : (2 : Nat) ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
    omega
  have hbi : Nat.testBit (y + 2 ^ i * W) i = Nat.testBit W 0 := by
    rw [tb_band y W i i hy, if_neg (by omega), Nat.sub_self]
  have hmod : (y + 2 ^ i * W) % 2 ^ i = y := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  -- the FALSE branch of the Hadamard
  have hfalse : update (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n (y + 2 ^ i * W)) (base + i) false
      = FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n (y + 2 ^ (i + 1) * (W / 2)) := by
    refine update_bandOverW bg base n i hin false _ _ (fun t _ => ?_)
    rw [tb_band y (W / 2) (i + 1) t hylt, tb_band y W i t hy]
    by_cases h1 : t < i
    · rw [if_pos (show t < i + 1 from by omega), if_neg (show ¬ (t = i) from by omega),
          if_pos h1]
    · by_cases h2 : t = i
      · rw [if_pos (show t < i + 1 from by omega), if_pos h2, h2]
        exact Nat.testBit_lt_two_pow hy
      · rw [if_neg (show ¬ (t < i + 1) from by omega), if_neg h2, if_neg h1, tb_div_two,
            show t - (i + 1) + 1 = t - i from by omega]
  -- the TRUE branch
  have htrue : update (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n (y + 2 ^ i * W)) (base + i) true
      = FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n ((2 ^ i + y) + 2 ^ (i + 1) * (W / 2)) := by
    refine update_bandOverW bg base n i hin true _ _ (fun t _ => ?_)
    rw [tb_band (2 ^ i + y) (W / 2) (i + 1) t hylt2, tb_band y W i t hy,
        show (2 : Nat) ^ i + y = y + 2 ^ i * 1 from by ring]
    by_cases h1 : t < i
    · rw [if_pos (show t < i + 1 from by omega), tb_band y 1 i t hy, if_pos h1,
          if_neg (show ¬ (t = i) from by omega), if_pos h1]
    · by_cases h2 : t = i
      · rw [if_pos (show t < i + 1 from by omega), tb_band y 1 i t hy,
            if_neg (show ¬ (t < i) from by omega), if_pos h2, h2, Nat.sub_self]
        rfl
      · rw [if_neg (show ¬ (t < i + 1) from by omega), if_neg h2, if_neg h1, tb_div_two,
            show t - (i + 1) + 1 = t - i from by omega]
  have hH : uc_eval (BaseUCom.H (base + i) : BaseUCom dim) * bketOver bg dim base n (y + 2 ^ i * W)
      = (Real.sqrt 2 / 2 : ℂ) • bketOver bg dim base n (y + 2 ^ (i + 1) * (W / 2))
        + (ph (bnat (Nat.testBit W 0) * 2 ^ i) (i + 1) * (Real.sqrt 2 / 2 : ℂ))
            • bketOver bg dim base n ((2 ^ i + y) + 2 ^ (i + 1) * (W / 2)) := by
    rw [FormalRV.QParam.Ex1.uc_eval_H_eq_pad, bketOver,
        f_to_vec_H_proved dim (base + i) (by omega), hfalse, htrue,
        bandOverW_band_at bg base n (y + 2 ^ i * W) i (by omega), hbi, sign_ph]
    rfl
  rw [stageMat, Matrix.mul_assoc,
      rung_acts_over dim base n i bg hbn hin (y + 2 ^ i * W) i (le_refl i), hmod, hbi,
      Matrix.mul_smul, hH, smul_add, smul_smul, smul_smul]
  rw [show ph (bnat (Nat.testBit W 0) * y) (i + 1)
          * (ph (bnat (Nat.testBit W 0) * 2 ^ i) (i + 1) * (Real.sqrt 2 / 2 : ℂ))
        = (Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1)
            * ph (bnat (Nat.testBit W 0) * 2 ^ i) (i + 1) from by ring,
      show ph (bnat (Nat.testBit W 0) * y) (i + 1) * (Real.sqrt 2 / 2 : ℂ)
        = (Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1) from by ring]

/-- ★ the zero-background reading, an INSTANCE of `stage_step_over`. -/
theorem stage_step (dim base n i : Nat) (hbn : base + n ≤ dim) (hin : i < n)
    (y W : Nat) (hy : y < 2 ^ i) :
    stageMat dim base i * bket dim base n (y + 2 ^ i * W)
      = ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1))
          • bket dim base n (y + 2 ^ (i + 1) * (W / 2))
        + ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit W 0) * y) (i + 1)
            * ph (bnat (Nat.testBit W 0) * 2 ^ i) (i + 1))
          • bket dim base n ((2 ^ i + y) + 2 ^ (i + 1) * (W / 2)) := by
  rw [← bketOver_false dim base n (y + 2 ^ i * W),
      ← bketOver_false dim base n (y + 2 ^ (i + 1) * (W / 2)),
      ← bketOver_false dim base n ((2 ^ i + y) + 2 ^ (i + 1) * (W / 2))]
  exact stage_step_over dim base n i (fun _ => false) hbn hin y W hy


/-! ## §Q.7 THE LADDER — the invariant, and its induction -/

/-- the state after `i` stages: a uniform superposition over the low `i` wires, each branch
    carrying the phase `e^{-2πi·y·rev(i,v₀)/2^i}`, with the high wires still holding `v₀`. -/
noncomputable def psi (dim base n i v0 : Nat) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ y ∈ Finset.range (2 ^ i),
    ((Real.sqrt 2 / 2 : ℂ) ^ i * ph (y * revN i v0) i) • bket dim base n (y + 2 ^ i * (v0 / 2 ^ i))

/-- `rev` at width `i+1` is `2·rev(i) + bitᵢ` — the corpus's own `revBits` recursion, read off
    `revBitsN_eq_fb`. -/
theorem revN_succ (i v : Nat) : revN (i + 1) v = 2 * revN i v + bnat (Nat.testBit v i) := by
  have h1 : revBitsN (i + 1) (i + 1) v
      = revBitsN i (i + 1) v + bitN v i * 2 ^ (i + 1 - 1 - i) := rfl
  have h2 : revBitsN i (i + 1) v = 2 ^ (i + 1 - i) * funbool_to_nat i (fun j => Nat.testBit v j) :=
    revBitsN_eq_fb (i + 1) v i (by omega)
  have h3 : revBitsN i i v = 2 ^ (i - i) * funbool_to_nat i (fun j => Nat.testBit v j) :=
    revBitsN_eq_fb i v i (le_refl i)
  have hbit : bitN v i = bnat (Nat.testBit v i) := by
    unfold bitN bnat
    rw [Nat.testBit_eq_decide_div_mod_eq]
  show revBitsN (i + 1) (i + 1) v = 2 * revBitsN i i v + bnat (Nat.testBit v i)
  have e1 : i + 1 - 1 - i = 0 := by omega
  have e2 : i + 1 - i = 1 := by omega
  have e3 : i - i = 0 := by omega
  rw [h1, h2, h3, hbit, e1, e2, e3]
  ring

/-- the state after `i` stages, over a general background — `psi` is the `bg = false` instance. -/
noncomputable def psiOver (bg : Nat → Bool) (dim base n i v0 : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ y ∈ Finset.range (2 ^ i),
    ((Real.sqrt 2 / 2 : ℂ) ^ i * ph (y * revN i v0) i)
      • bketOver bg dim base n (y + 2 ^ i * (v0 / 2 ^ i))

theorem psiOver_false (dim base n i v0 : Nat) :
    psiOver (fun _ => false) dim base n i v0 = psi dim base n i v0 := by
  simp only [psiOver, psi, bketOver_false]

theorem ladder_acts_over (dim base n : Nat) (bg : Nat → Bool)
    (hbn : base + n ≤ dim) (v0 : Nat) :
    ∀ i, i ≤ n → ascMat (stageMat dim base) i * bketOver bg dim base n v0 = psiOver bg dim base n i v0 := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [ascMat_zero, Matrix.one_mul, psiOver]
      simp [ph_zero]
  | succ i ih =>
      intro hi1
      have hin : i < n := by omega
      have hW : v0 / 2 ^ (i + 1) = (v0 / 2 ^ i) / 2 := by
        rw [Nat.div_div_eq_div_mul, show (2 : Nat) ^ i * 2 = 2 ^ (i + 1) from by ring]
      have hbit : Nat.testBit (v0 / 2 ^ i) 0 = Nat.testBit v0 i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        simp
      rw [ascMat_succ, Matrix.mul_assoc, ih (by omega), psiOver, Matrix.mul_sum]
      have hterm : ∀ y ∈ Finset.range (2 ^ i),
          stageMat dim base i
              * (((Real.sqrt 2 / 2 : ℂ) ^ i * ph (y * revN i v0) i)
                  • bketOver bg dim base n (y + 2 ^ i * (v0 / 2 ^ i)))
            = (((Real.sqrt 2 / 2 : ℂ) ^ i * ph (y * revN i v0) i)
                  * ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit v0 i) * y) (i + 1)))
                • bketOver bg dim base n (y + 2 ^ (i + 1) * (v0 / 2 ^ (i + 1)))
              + (((Real.sqrt 2 / 2 : ℂ) ^ i * ph (y * revN i v0) i)
                  * ((Real.sqrt 2 / 2 : ℂ) * ph (bnat (Nat.testBit v0 i) * y) (i + 1)
                      * ph (bnat (Nat.testBit v0 i) * 2 ^ i) (i + 1)))
                • bketOver bg dim base n ((2 ^ i + y) + 2 ^ (i + 1) * (v0 / 2 ^ (i + 1))) := by
        intro y hy
        rw [Finset.mem_range] at hy
        rw [Matrix.mul_smul,
            stage_step_over dim base n i bg hbn hin y (v0 / 2 ^ i) hy, hbit, hW, smul_add,
            smul_smul, smul_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, psiOver,
          show (2 : Nat) ^ (i + 1) = 2 ^ i + 2 ^ i from by ring, Finset.sum_range_add]
      have hpow : (2 : Nat) ^ i + 2 ^ i = 2 ^ (i + 1) := by ring
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun y hy => ?_))
        (Finset.sum_congr rfl (fun y hy => ?_))
      · rw [Finset.mem_range] at hy
        rw [hpow, hW]
        congr 1
        rw [revN_succ i v0, pow_succ]
        rw [show y * (2 * revN i v0 + bnat (Nat.testBit v0 i))
              = 2 * (y * revN i v0) + bnat (Nat.testBit v0 i) * y from by ring,
            ph_add, ph_double]
        ring
      · rw [Finset.mem_range] at hy
        rw [hpow, hW]
        congr 1
        rw [revN_succ i v0, pow_succ]
        rw [show (2 ^ i + y) * (2 * revN i v0 + bnat (Nat.testBit v0 i))
              = (2 * (y * revN i v0) + (bnat (Nat.testBit v0 i) * y
                  + bnat (Nat.testBit v0 i) * 2 ^ i)) + 2 ^ (i + 1) * revN i v0 from by ring,
            ph_shift, ph_add, ph_add, ph_double]
        ring

/-- ★ the zero-background reading, an INSTANCE of `ladder_acts_over`. -/
theorem ladder_acts (dim base n : Nat) (hbn : base + n ≤ dim) (v0 : Nat) :
    ∀ i, i ≤ n → ascMat (stageMat dim base) i * bket dim base n v0 = psi dim base n i v0 := by
  intro i hi
  rw [← bketOver_false dim base n v0, ← psiOver_false dim base n i v0]
  exact ladder_acts_over dim base n (fun _ => false) hbn v0 i hi


/-! ## §Q.8 THE REVERSING SWAP LAYER -/

theorem swpMat_basis (dim A B : Nat) (hA : A < dim) (hB : B < dim) (hne : A ≠ B) (f : BasisFn) :
    swpMat dim A B * f_to_vec dim f = f_to_vec dim (swapAct A B f) := by
  rw [swpMat, Matrix.mul_assoc, Matrix.mul_assoc,
      f_to_vec_CNOT_proved dim A B f hA hB hne,
      f_to_vec_CNOT_proved dim B A _ hB hA (Ne.symm hne),
      f_to_vec_CNOT_proved dim A B _ hA hB hne]
  congr 1
  funext k
  simp only [swapAct, update]
  by_cases h0 : k = A <;> by_cases h1 : k = B <;>
    simp [h0, h1, hne, Ne.symm hne] <;> cases f A <;> cases f B <;> simp

theorem swapFoldMat_acts (dim : Nat) (wa wb : Nat → Nat) :
    ∀ (m : Nat), (∀ k, k < m → wa k < dim ∧ wb k < dim ∧ wa k ≠ wb k) → ∀ f : BasisFn,
      ascMat (fun k => swpMat dim (wa k) (wb k)) m * f_to_vec dim f
        = f_to_vec dim (swapFold wa wb m f) := by
  intro m
  induction m with
  | zero => intro _ f; rw [ascMat_zero, Matrix.one_mul]; rfl
  | succ k ih =>
      intro hd f
      obtain ⟨h1, h2, h3⟩ := hd k (by omega)
      rw [ascMat_succ, Matrix.mul_assoc, ih (fun j hj => hd j (by omega)) f,
          swpMat_basis dim (wa k) (wb k) h1 h2 h3, swapFold_succ]

theorem swapFold_band_over (bg : Nat → Bool) (base n w : Nat) :
    swapFold (fun k => base + k) (fun k => base + n - 1 - k) (n / 2)
        (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n w)
      = FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n (revN n w) := by
  have hwa : ∀ a b, a < n / 2 → b < n / 2 → base + a = base + b → a = b := by
    intro a b _ _ h; omega
  have hwb : ∀ a b, a < n / 2 → b < n / 2 → base + n - 1 - a = base + n - 1 - b → a = b := by
    intro a b ha hb h; omega
  have hab : ∀ a b, a < n / 2 → b < n / 2 → base + a ≠ base + n - 1 - b := by
    intro a b ha hb; omega
  funext j
  by_cases hj : base ≤ j ∧ j < base + n
  · obtain ⟨hj1, hj2⟩ := hj
    have hjt : j = base + (j - base) := by omega
    have htn : j - base < n := by omega
    rw [hjt, bandOverW_band_at bg base n (revN n w) _ htn, testBit_revN n w _ htn]
    by_cases hc1 : j - base < n / 2
    · rw [(swapFold_at (fun k => base + k) (fun k => base + n - 1 - k)
            (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n w) (n / 2) hwa hwb hab
            (n / 2) (le_refl _) (j - base) hc1).1,
          show base + n - 1 - (j - base) = base + (n - 1 - (j - base)) from by omega,
          bandOverW_band_at bg base n w _ (by omega)]
    · by_cases hc2 : n - 1 - (j - base) < n / 2
      · have hh := (swapFold_at (fun k => base + k) (fun k => base + n - 1 - k)
            (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n w) (n / 2)
            hwa hwb hab (n / 2) (le_refl _) (n - 1 - (j - base)) hc2).2
        rw [show base + n - 1 - (n - 1 - (j - base)) = base + (j - base) from by omega] at hh
        rw [hh, bandOverW_band_at bg base n w _ (by omega)]
      · rw [swapFold_off (fun k => base + k) (fun k => base + n - 1 - k)
              (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n w) (base + (j - base)) (n / 2)
              (fun i hi => ⟨show base + (j - base) ≠ base + i from by omega,
                            show base + (j - base) ≠ base + n - 1 - i from by omega⟩),
            bandOverW_band_at bg base n w _ htn]
        congr 1
        omega
  · have hj' : j < base ∨ base + n ≤ j := by omega
    rw [swapFold_off (fun k => base + k) (fun k => base + n - 1 - k)
          (FormalRV.QParam.Ex1W.bandOverW bg (fun i => base + i) n w) j (n / 2)
          (fun i hi => ⟨show j ≠ base + i from by omega,
                        show j ≠ base + n - 1 - i from by omega⟩),
        FormalRV.QParam.Ex1W.bandOverW_off bg (fun i => base + i) w n j
          (fun t ht => show j ≠ base + t from by omega), FormalRV.QParam.Ex1W.bandOverW_off bg (fun i => base + i) (revN n w) n j
          (fun t ht => show j ≠ base + t from by omega)]

theorem swapLayer_acts_over (dim base n : Nat) (bg : Nat → Bool)
    (hbn : base + n ≤ dim) (w : Nat) :
    ascMat (fun k => swpMat dim (base + k) (base + n - 1 - k)) (n / 2) * bketOver bg dim base n w
      = bketOver bg dim base n (revN n w) := by
  rw [bketOver, swapFoldMat_acts dim (fun k => base + k) (fun k => base + n - 1 - k) (n / 2)
        (fun k hk => ⟨show base + k < dim from by omega,
                      show base + n - 1 - k < dim from by omega,
                      show base + k ≠ base + n - 1 - k from by omega⟩) _,
      swapFold_band_over bg base n w, bketOver]

/-- ★ zero-background instances of the two above. -/
theorem swapFold_band (base n w : Nat) :
    swapFold (fun k => base + k) (fun k => base + n - 1 - k) (n / 2)
        (FormalRV.QParam.Ex1.bandAssign base n w)
      = FormalRV.QParam.Ex1.bandAssign base n (revN n w) := by
  have h := swapFold_band_over (fun _ => false) base n w
  simpa only [FormalRV.QParam.Ex1W.bandOverW_false,
    ← FormalRV.QParam.Ex1.bandAssign_eq_bandAssignW] using h

theorem swapLayer_acts (dim base n : Nat) (hbn : base + n ≤ dim) (w : Nat) :
    ascMat (fun k => swpMat dim (base + k) (base + n - 1 - k)) (n / 2) * bket dim base n w
      = bket dim base n (revN n w) := by
  rw [← bketOver_false dim base n w, ← bketOver_false dim base n (revN n w)]
  exact swapLayer_acts_over dim base n (fun _ => false) hbn w


/-! ## §Q.8b `rev` IS AN INVOLUTION ON `[0, 2ⁿ)` -/

theorem revN_lt (n v : Nat) : revN n v < 2 ^ n := by
  have h : revN n v = funbool_to_nat n (fun j => Nat.testBit v j) := by
    rw [show revN n v = revBitsN n n v from rfl, revBitsN_eq_fb n v n (le_refl n)]
    simp
  rw [h]
  exact funbool_to_nat_lt n _

theorem revN_revN (n x : Nat) (hx : x < 2 ^ n) : revN n (revN n x) = x := by
  refine Nat.eq_of_testBit_eq (fun t => ?_)
  by_cases ht : t < n
  · rw [testBit_revN n (revN n x) t ht, testBit_revN n x _ (by omega),
        show n - 1 - (n - 1 - t) = t from by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (revN_lt n (revN n x))
          (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ## §Q.8c THE WHOLE GADGET, AS A STATE MAP -/

theorem qftInvMat_acts_over (dim base n : Nat) (bg : Nat → Bool)
    (hbn : base + n ≤ dim) (x : Nat) (hx : x < 2 ^ n) :
    qftInvMat dim base n * bketOver bg dim base n (revN n x)
      = ∑ y ∈ Finset.range (2 ^ n),
          ((Real.sqrt 2 / 2 : ℂ) ^ n * ph (y * x) n) • bketOver bg dim base n (revN n y) := by
  rw [qftInvMat, Matrix.mul_assoc,
      ladder_acts_over dim base n bg hbn (revN n x) n (le_refl n), psiOver,
      revN_revN n x hx, Nat.div_eq_of_lt (revN_lt n x), Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Matrix.mul_smul, Nat.mul_zero, Nat.add_zero,
      swapLayer_acts_over dim base n bg hbn y]

/-- ★ the zero-background reading, an INSTANCE of `qftInvMat_acts_over`. -/
theorem qftInvMat_acts (dim base n : Nat) (hbn : base + n ≤ dim) (x : Nat) (hx : x < 2 ^ n) :
    qftInvMat dim base n * bket dim base n (revN n x)
      = ∑ y ∈ Finset.range (2 ^ n),
          ((Real.sqrt 2 / 2 : ℂ) ^ n * ph (y * x) n) • bket dim base n (revN n y) := by
  rw [← bketOver_false dim base n (revN n x)]
  rw [qftInvMat_acts_over dim base n (fun _ => false) hbn x hx]
  exact Finset.sum_congr rfl (fun y _ => by rw [bketOver_false])

/-! ## §Q.9 THE PARSE, AND THE ROW -/

theorem shQftInv_binders :
    shQftInvReq.binders = [("x", some ((SExpr.lit 2).pow (SExpr.var "n")))] := rfl

/-- the band both assertions name. -/
def qBand : Band := .range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n"))

/-- the parsed `ensures` coefficient `ω(-(x·y), 2ⁿ) / √(2ⁿ)`. -/
def qCoeff : SExpr :=
  (SExpr.omega (SExpr.neg ((SExpr.var "x").mul (SExpr.var "y")))
      ((SExpr.lit 2).pow (SExpr.var "n"))).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt

theorem shQftInv_assumes : shQftInvReq.assumes
    = some { ket := .w (.ketE (.app "rev" [.var "n", .var "x"]) qBand) } := rfl

theorem shQftInv_ensures : shQftInvReq.ensures
    = some { ket := Ket.sum "y" ((SExpr.lit 2).pow (SExpr.var "n"))
                      (.smul qCoeff
                        (.w (.ketE (.app "rev" [.var "n", .var "y"]) qBand))) } := rfl

/-- ★ the parsed coefficient IS `2^{-n/2}·e^{-2πi·y·x/2ⁿ}` — the `ω` arm read off the interpreter,
    not assumed. -/
theorem qftInv_coeff (F : Nat) (c : Ctx) (n j k : Nat)
    (hpow : SExpr.evalF shDefs F c ((SExpr.lit 2).pow (SExpr.var "n")) = ((2 ^ n : Nat) : ℂ))
    (hx : SExpr.evalF shDefs F c (SExpr.var "x") = (j : ℂ))
    (hy : SExpr.evalF shDefs F c (SExpr.var "y") = (k : ℂ)) :
    SExpr.evalF shDefs F c qCoeff = (Real.sqrt 2 / 2 : ℂ) ^ n * ph (k * j) n := by
  have hcast : ((2 ^ n : Nat) : ℂ) = (2 : ℂ) ^ n := by push_cast; ring
  have hre : (((2 ^ n : Nat) : ℂ)).re = (2 : ℝ) ^ n := by
    rw [Complex.natCast_re]
    push_cast
    ring
  have hne : ((2 ^ n : Nat) : ℂ) ≠ 0 := by
    rw [hcast]; exact pow_ne_zero _ two_ne_zero
  have hneg : SExpr.evalF shDefs F c (SExpr.neg ((SExpr.var "x").mul (SExpr.var "y")))
      = -((j : ℂ) * (k : ℂ)) := by
    conv_lhs => rw [SExpr.evalF]
    congr 1
    conv_lhs => rw [SExpr.evalF]
    rw [hx, hy]
  have hom : SExpr.evalF shDefs F c
        (SExpr.omega (SExpr.neg ((SExpr.var "x").mul (SExpr.var "y")))
          ((SExpr.lit 2).pow (SExpr.var "n")))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((j : ℂ) * (k : ℂ)))
          / ((2 ^ n : Nat) : ℂ)) := by
    conv_lhs => rw [SExpr.evalF]
    simp only [hneg, hpow]
    rw [if_neg hne]
  have hsq : SExpr.evalF shDefs F c ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
      = ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hpow, hre]
  have hdiv : SExpr.evalF shDefs F c qCoeff
      = SExpr.evalF shDefs F c
          (SExpr.omega (SExpr.neg ((SExpr.var "x").mul (SExpr.var "y")))
            ((SExpr.lit 2).pow (SExpr.var "n")))
        / SExpr.evalF shDefs F c ((SExpr.lit 2).pow (SExpr.var "n")).sqrt := by
    conv_lhs => rw [qCoeff, SExpr.evalF]
  rw [hdiv, hom, hsq, FormalRV.QParam.Ex1.sqrt2_half_pow, ph]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (-((j : ℂ) * (k : ℂ))) / ((2 ^ n : Nat) : ℂ)
        = -(2 * (Real.pi : ℂ) * Complex.I) * ((k * j : Nat) : ℂ) / ((2 : ℂ) ^ n) from by
      push_cast
      ring]
  ring

theorem shQftInv_correct (F : Nat) (c : Ctx) (dim base n : Nat)
    (hbn : base + n ≤ dim)
    (hbnd : toN (SExpr.evalF shDefs F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hB : ∀ z : ℂ, SExpr.evalF shDefs F (c.withVar "x" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF shDefs F (c.withVar "x" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hB2 : ∀ z w : ℂ, SExpr.evalF shDefs F ((c.withVar "x" z).withVar "y" w)
            (SExpr.var "base") = (base : ℂ))
    (hH2 : ∀ z w : ℂ, SExpr.evalF shDefs F ((c.withVar "x" z).withVar "y" w)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd2 : ∀ z : ℂ, toN (SExpr.evalF shDefs F (c.withVar "x" z)
            ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hpow2 : ∀ z w : ℂ, SExpr.evalF shDefs F ((c.withVar "x" z).withVar "y" w)
            ((SExpr.lit 2).pow (SExpr.var "n")) = ((2 ^ n : Nat) : ℂ))
    (hrevPre : ∀ j : Nat, toN (SExpr.evalF shDefs F (c.withVar "x" (j : ℂ))
            (SExpr.app "rev" [.var "n", .var "x"])) = revN n j)
    (hrevPost : ∀ j k : Nat, toN (SExpr.evalF shDefs F
            ((c.withVar "x" (j : ℂ)).withVar "y" (k : ℂ))
            (SExpr.app "rev" [.var "n", .var "y"])) = revN n k) :
    specTriple shQftInvReq shDefs F c dim (qftInvCom dim base n) := by
  have hxv : ∀ (z w : ℂ),
      SExpr.evalF shDefs F ((c.withVar "x" z).withVar "y" w) (SExpr.var "x") = z := by
    intro z w
    simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar]
  have hyv : ∀ (z w : ℂ),
      SExpr.evalF shDefs F ((c.withVar "x" z).withVar "y" w) (SExpr.var "y") = w := by
    intro z w
    simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar]
  refine specTriple_of_conjugation shQftInvReq shDefs F c dim _ (qftInvMat dim base n)
    (c_eval_qftInvCom dim base n) _ _ shQftInv_assumes shQftInv_ensures rfl ?_
  rw [shQftInv_binders]
  intro j hj
  rw [hbnd] at hj
  -- the `assumes` state
  have hpre : Ket.toVec shDefs F (c.withVar "x" (j : ℂ)) dim
        (.w (.ketE (.app "rev" [.var "n", .var "x"]) qBand))
      = bket dim base n (revN n j) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl, bket]
    congr 1
    simp only [basisOf, qBand,
      wires_range2 shDefs F _ (SExpr.var "base") ((SExpr.var "base").add (SExpr.var "n"))
        base n (hB _) (hH _), hrevPre j]
    exact writeBits_range_base base n (revN n j)
  -- the `ensures` state
  have hbr : ∀ k : Nat,
      Ket.toVec shDefs F ((c.withVar "x" (j : ℂ)).withVar "y" ((k : Nat) : ℂ)) dim
          (.smul qCoeff (.w (.ketE (.app "rev" [.var "n", .var "y"]) qBand)))
        = ((Real.sqrt 2 / 2 : ℂ) ^ n * ph (k * j) n) • bket dim base n (revN n k) := by
    intro k
    rw [toVec_smul, qftInv_coeff F _ n j k (hpow2 _ _) (hxv _ _) (hyv _ _),
        toVec_of_isBasis _ _ _ _ _ rfl, bket]
    congr 2
    simp only [basisOf, qBand,
      wires_range2 shDefs F _ (SExpr.var "base") ((SExpr.var "base").add (SExpr.var "n"))
        base n (hB2 _ _) (hH2 _ _), hrevPost j k]
    exact writeBits_range_base base n (revN n k)
  have hpost : Ket.toVec shDefs F (c.withVar "x" (j : ℂ)) dim
        (Ket.sum "y" ((SExpr.lit 2).pow (SExpr.var "n"))
          (.smul qCoeff (.w (.ketE (.app "rev" [.var "n", .var "y"]) qBand))))
      = ∑ y ∈ Finset.range (2 ^ n),
          ((Real.sqrt 2 / 2 : ℂ) ^ n * ph (y * j) n) • bket dim base n (revN n y) := by
    rw [toVec_sum, hbnd2]
    simp [hbr, finset_range_sum_eq_list, map_flatMap_singleton]
  show qftInvMat dim base n * Ket.toVec shDefs F (c.withVar "x" (j : ℂ)) dim _ = _
  rw [hpre, hpost, qftInvMat_acts dim base n hbn j hj]

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  Every hypothesis of `shQftInv_correct` is an evaluation
    fact about the PARSE, and an unsatisfiable one would make the row prove nothing while going
    green.  They are inhabited: at `n = 2`, `base = 0`, `dim = 2` — a width that really runs the
    ladder AND the reversing swap layer (`n / 2 = 1`, so the swap is not a zero-trip loop). -/
theorem shQftInv_row_is_satisfiable (F : Nat) :
    specTriple shQftInvReq shDefs (F + 4)
      { vars := [("n", ((2 : Nat) : ℂ)), ("base", ((0 : Nat) : ℂ))] } 2
      (qftInvCom 2 0 2) := by
  refine shQftInv_correct (F + 4) _ 2 0 2 (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine valN_toN ?_
    refine valN_pow _ _ _ _ _ 2 2 (valN_lit _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.lookupVar]
  · intro z
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine valN_add _ _ _ _ _ 0 2 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · intro z w
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  · intro z w
    refine valN_add _ _ _ _ _ 0 2 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · intro z
    refine valN_toN ?_
    refine valN_pow _ _ _ _ _ 2 2 (valN_lit _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  · intro z w
    refine valN_pow _ _ _ _ _ 2 2 (valN_lit _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_
    simp [Ctx.withVar, Ctx.lookupVar]
  · intro j
    refine valN_toN ?_
    exact sh_rev_value F _ (SExpr.var "n") (SExpr.var "x") 2 j
      (by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
      (by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · intro j k
    refine valN_toN ?_
    exact sh_rev_value F _ (SExpr.var "n") (SExpr.var "y") 2 k
      (by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
      (by refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])

/-- ⚠ ANTI-VACUITY, second half: the CIRCUIT the row is about is the one the `.prog` lowers to,
    and it is not `cskip` — at `n = 2` it carries a rung, two Hadamards and a swap. -/
theorem qftInvCom_is_not_skip : qftInvCom 2 0 2 ≠ Com.cskip := by
  intro h
  exact absurd h (by simp [qftInvCom, ascCom, stageCom, swp])

end QftInv

end FormalRV.QParamSpec.CorpusShor
