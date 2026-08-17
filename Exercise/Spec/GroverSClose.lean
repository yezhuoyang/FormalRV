/-
  Exercise.Spec.GroverSClose — ★★★★★★ **`grover_S` IS DISCHARGED.  GROVER IS 5 OF 6.**

  `grover_S_holds : Exercise.Spec.Grover.grover_S` — the SHIPPED `def`, unedited: from `|0…0⟩`,
  after `k` iterations, the probability the record band reads `s` is EXACTLY `sin²((2k+1)θ)`,
  ∀ `dim`, ∀ `n k s anc rec`, on the program's OWN lowering.

  THE CHAIN, all landed this session:
    L1  circuit ⟶ state       `GroverIterate`, unconditional via `GroverBandSpan.bandSpan_holds`
    L2  state ⟶ amplitudes    `GroverL2`   (the `rawStep` recurrence — its cited source file
                               `L2_recurrence.lean` never existed, so it had to be PROVED)
    L3  amplitudes ⟶ closed   `GroverClosedForm.groverProb_eq_sq`
    READ the Born read-off    `GroverRead`
    INIT initial state+k-loop `GroverInit.grover_S_of_tripBody` (reduces `grover_S` to ONE hypothesis)
    BRIDGE lowering = matrix  `GroverBridge` (via the shipped `comUnitary`/`c_eval_of_comUnitary`)
  and this file composes BRIDGE with L1 to discharge that last hypothesis.

  ⚠ THE ONE REAL MISMATCH, AND HOW IT WAS CLOSED WITHOUT WEAKENING ANYTHING.
  `GroverBridge` required the STRICT `base + anc + n < dim`; `GroverW` supplies only
  `anc + (n−2) + n ≤ dim`, which degenerates at `n = 2`
  (`control_the_strict_dim_bound_is_not_supplied_by_W` exhibits `GroverW 4 2 1 3 2 2` holding while
  `0+2+2 < 4` is false).  The strict bound was pure SLACK: `mcz_gadget_basisAct`'s proof only feeds
  it to `omega`s that the NON-STRICT bound already discharges.  §1–§3 re-prove the shipped
  theorems with `<` relaxed to `≤`, statement only.
  ★ `grover_S` itself is untouched — `control_S_is_the_shipped_def` pins the type, and
  `control_S_at_the_excluded_corner` exhibits `S` AT the `n = 2, dim = 4` point the strict bound
  had excluded.

  ⚠ FOLLOW-UP THE OWNER SHOULD TAKE: §1–§3 are duplicates existing only to relax `<` to `≤`.  The
  clean landing is to change the bound IN PLACE in `GroverDiffusion.lean` (`mcz_gadget_basisAct`,
  `midSpecOffBandZero_mcz`, `midSpecOffBandZero_forall_n`, `grover_iterate_mcz_forall_n`) and
  `GroverBridge.lean` (both `grover_iterate_lowering_is_the_L1_*`), then delete §1–§3.  Every
  downstream `omega` already discharges from the weaker bound and every call site passes a strict
  bound, so no caller breaks.
-/
/-
  Exercise.Spec.GroverSClose — ★★★★★★ `grover_S` IS A THEOREM.

  `GroverInit.grover_S_of_tripBody` reduces the SHIPPED `grover_S` to ONE hypothesis,
  `GroverTripBody`.  `GroverBridge.grover_iterate_lowering_is_the_L1_matrix_product` proves, about
  the SAME term, that the trip body's lowering IS L1's matrix product, and
  `GroverBandSpan.bandSpan_holds` makes L1's amplitude law unconditional.  This file composes them.

  ⚠ THE ONE REAL GAP THAT HAD TO BE CLOSED — the `dim` hypothesis.  The bridge is stated at
  `base + anc + n < dim` (STRICT), inherited from `GroverMcz.mcz_gadget_basisAct`.  `GroverW` gives
  only `anc + (n−2) + n ≤ dim`, and at `n = 2` those differ (`anc + 2 ≤ dim` vs `anc + 2 < dim`) —
  exactly the gap `GroverAssembly.lean` §4 records.  §1 below re-derives `mcz_gadget_basisAct` at
  `base + anc + n ≤ dim`, which IS implied by `GroverW` at every `n ≥ 2`; the proof is the shipped
  one, unchanged — only the `omega` side conditions are re-discharged, and each of them
  (`off + 1 < dim` on the `CZ` arm, `off + anc + (n−3) < dim` on the AND-chain arm) is strictly
  weaker than what was assumed.  NOTHING IS WEAKENED: `grover_S` is the shipped `def`, unedited.
-/
import Exercise.Spec.GroverInit
import Exercise.Spec.GroverBridge
import Exercise.Spec.GroverBandSpan
import Exercise.Spec.GroverAncilla
import Exercise.Spec.GroverDepth
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Exercise.Spec.GroverSClose

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Lang (elabAt)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary c_eval_of_comUnitary)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Lang.Ex1 (bandMat bandAssign)
open Exercise.Spec.Grover
open Exercise.Spec.Grover.L1
open Exercise.Spec.Grover.L2
open Exercise.Spec.GroverMcz
open Exercise.Spec.GroverInit
open GroverLowerBridge (LowersTo lowersTo_seq lowersTo_groverOracle lowersTo_groverDiffusion)
open Matrix

/-! ## §1. `mcz_gadget_basisAct` AT THE NON-STRICT `dim` BOUND

The shipped proof, verbatim; only the `omega` obligations are re-discharged.  On the `CZ` arm
(`n = 2`) all that is needed is `off + 1 < dim`, and `n ≤ anc` with `2 ≤ n` already gives
`off + 4 ≤ dim`; on the AND-chain arm (`n ≥ 3`) all that is needed is `off + anc + (n−3) < dim`. -/

theorem mcz_gadget_basisAct_le {dim : Nat} (aenv : ArrEnv) (env envL : VarEnv) (fu off : Nat)
    (nE ancE : GExpr)
    (h2 : 2 ≤ nE.eval env aenv) (hna : nE.eval env aenv ≤ ancE.eval env aenv)
    (hdim : off + ancE.eval env aenv + nE.eval env aenv ≤ dim) :
    ∃ (M : BaseCom dim) (U : BaseUCom dim) (mark : (Nat → Bool) → Bool),
      (elabAt groverGenv aenv (fu + 9) env
        (Circ.call "mcz" [nE, ancE] MapExpr.idM)).toBaseCom aenv dim envL off = some M
      ∧ comUnitary M = some U
      ∧ BasisAct dim (uc_eval U) (signFlip mark) id
      ∧ ∀ g : Nat → Bool,
          (∀ j, j + 3 ≤ nE.eval env aenv → g (off + ancE.eval env aenv + j) = false) →
          mark g = conjUpto off g (nE.eval env aenv - 2) := by
  rcases Nat.lt_or_ge (nE.eval env aenv) 3 with hlt | hge
  · obtain ⟨M, hM, hU⟩ := mcz_cz_arm (dim := dim) aenv env envL fu off nE ancE (by omega)
    refine ⟨M, _, fun g => g (off + 0) && g (off + 1), hM, hU, ?_, ?_⟩
    · exact basisAct_kickU dim (off + 0) (off + 1) (by omega) (by omega) (by omega)
    · intro g _
      rw [show nE.eval env aenv - 2 = 0 by omega]
      rfl
  · obtain ⟨M, hM, hU⟩ := mcz_chain_arm (dim := dim) aenv env envL fu off nE ancE hge
    refine ⟨M, _, mczMark off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1), hM, hU, ?_, ?_⟩
    · exact mcz_body_basisAct dim off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1)
        (by omega) (by omega)
    · intro g hzero
      rw [mczMark_eq_conjUpto off (ancE.eval env aenv) (nE.eval env aenv - 2 - 1) (by omega) g
            (fun j hj => hzero j (by omega)),
        show nE.eval env aenv - 2 - 1 + 1 = nE.eval env aenv - 2 by omega]

/-! ## §2. THE BRIDGE AT THE NON-STRICT `dim` BOUND

`GroverBridge.grover_iterate_lowering_is_the_L1_matrix_product`, verbatim, on §1. -/

theorem iterate_lowering_is_the_L1_matrix_product_le
    {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env envL : VarEnv)
    (fu base n s anc : Nat)
    (hn : (GExpr.var "n").eval env aenv = n)
    (hs : (GExpr.var "s").eval env aenv = s)
    (hanc : (GExpr.var "anc").eval env aenv = anc)
    (h2 : 2 ≤ n) (hna : n ≤ anc) (hdim : base + anc + n ≤ dim) (hsn : s < 2 ^ n) :
    ∃ (C : BaseCom dim) (U : BaseUCom dim) (Dorc Dmcz : Square dim),
      (elabAt groverGenv aenv (fu + 14) env
          (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
            ⨾ Exercise.Programs.groverDiffusion)).toBaseCom aenv dim envL base = some C
      ∧ comUnitary C = some U
      ∧ (∃ mark : (Nat → Bool) → Bool, BasisAct dim Dorc (signFlip mark) id
          ∧ ∀ x : Nat, x < 2 ^ n →
              (mark (maskPerm base (Nat.testBit s) n (bandAssign base n x)) = true ↔ x = s))
      ∧ MidSpecOffBandZero dim base n
          (maskMat dim base (fun _ => false) n * Dmcz * maskMat dim base (fun _ => false) n)
      ∧ uc_eval U
          = (bandMat dim base n
              * (maskMat dim base (fun _ => false) n * Dmcz
                  * maskMat dim base (fun _ => false) n)
              * bandMat dim base n)
            * (maskMat dim base (Nat.testBit s) n * Dorc
                * maskMat dim base (Nat.testBit s) n) := by
  obtain ⟨Mo, Uo, marko, hMo, hUo, hacto, hmarko⟩ :=
    mcz_gadget_basisAct_le (dim := dim) aenv env envL (fu + 1) base
      (GExpr.lit n) (GExpr.lit anc) h2 hna (by exact hdim)
  obtain ⟨Mm, Um, markm, hMm, hUm, hactm, hmarkm⟩ :=
    mcz_gadget_basisAct_le (dim := dim) aenv env envL (fu + 1) base
      (GExpr.var "n") (GExpr.var "anc") (by rw [hn]; exact h2) (by rw [hn, hanc]; exact hna)
      (by rw [hn, hanc]; exact hdim)
  rw [hn, hanc] at hmarkm
  have hspec : MidSpecOffBandZero dim base n
      (maskMat dim base (fun _ => false) n * uc_eval Um
        * maskMat dim base (fun _ => false) n) :=
    midSpecOffBandZero_of_masked_gadget (dim := dim) (base := base) (anc := anc) (n := n)
      h2 hna (by omega) hactm hmarkm
  have hOrc := lowersTo_groverOracle (dim := dim) hd aenv env envL (fu + 1) base
    (GExpr.var "n") (GExpr.var "s") (GExpr.var "anc") (uc_eval Uo)
    (by rw [hn, hanc]; exact ⟨Mo, Uo, hMo, hUo, rfl⟩)
  have hDif := lowersTo_groverDiffusion (dim := dim) hd aenv env envL fu base (uc_eval Um)
    ⟨Mm, Um, hMm, hUm, rfl⟩
  rw [hn, hs] at hOrc
  rw [hn] at hDif
  have hIter : LowersTo (dim := dim) aenv envL base
      (elabAt groverGenv aenv (fu + 13 + 1) env
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ Exercise.Programs.groverDiffusion))
      ((bandMat dim base n
          * (maskMat dim base (fun _ => false) n * uc_eval Um
              * maskMat dim base (fun _ => false) n)
          * bandMat dim base n)
        * (maskMat dim base (Nat.testBit s) n * uc_eval Uo
            * maskMat dim base (Nat.testBit s) n)) := by
    rw [FormalRV.Lang.elab_seq]
    exact lowersTo_seq hOrc hDif
  obtain ⟨C, U, hC, hU, hUval⟩ := hIter
  exact ⟨C, U, uc_eval Uo, uc_eval Um, hC, hU, ⟨marko, hacto, fun x hx =>
    mcz_masked_marks_exactly_one (base := base) (anc := anc) (n := n) h2 hna
      (fun g hg => hmarko g hg) s x hsn hx⟩, hspec, hUval⟩

/-! ## §3. …AND THE AMPLITUDE LAW, UNCONDITIONAL (`BandSpan` is `bandSpan_holds`) -/

theorem iterate_lowering_obeys_l1Update
    {dim : Nat} (hd : 0 < dim) (aenv : ArrEnv) (env envL : VarEnv)
    (fu base n s anc : Nat)
    (hn : (GExpr.var "n").eval env aenv = n)
    (hs : (GExpr.var "s").eval env aenv = s)
    (hanc : (GExpr.var "anc").eval env aenv = anc)
    (h2 : 2 ≤ n) (hna : n ≤ anc) (hdim : base + anc + n ≤ dim) (hsn : s < 2 ^ n)
    (α : Nat → ℂ) :
    ∃ C : BaseCom dim,
      (elabAt groverGenv aenv (fu + 14) env
          (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
            ⨾ Exercise.Programs.groverDiffusion)).toBaseCom aenv dim envL base = some C
      ∧ c_eval C (superOf dim (Finset.range (2 ^ n)) α (bandAssign base n))
          = superOf dim (Finset.range (2 ^ n)) (l1Update n s α) (bandAssign base n) := by
  obtain ⟨C, U, Dorc, Dmcz, hC, hU, ⟨mark, hact, hone⟩, hspec, hUval⟩ :=
    iterate_lowering_is_the_L1_matrix_product_le (dim := dim) hd aenv env envL
      fu base n s anc hn hs hanc h2 hna hdim hsn
  refine ⟨C, hC, ?_⟩
  have hkey := grover_iterate_on_superOf_clean
    Exercise.Spec.Grover.L1.BandSpanProof.bandSpan_holds dim base n (by omega) (Nat.testBit s)
    hact _ hspec α
  rw [c_eval_of_comUnitary hd C U hU, hUval]
  have hconj : ∀ (A B : Square dim) (ρ : Square dim),
      (A * B) * ρ * (A * B)ᴴ = A * (B * ρ * Bᴴ) * Aᴴ := by
    intro A B ρ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hconj, hkey]
  have hsum : ∀ y ∈ Finset.range (2 ^ n),
      (if mark (maskPerm base (Nat.testBit s) n (bandAssign base n y)) then -(α y) else α y)
        = (if y = s then -(α y) else α y) := by
    intro y hy
    by_cases hyy : y = s
    · rw [if_pos ((hone y (Finset.mem_range.mp hy)).mpr hyy), if_pos hyy]
    · rw [if_neg (fun hc => hyy ((hone y (Finset.mem_range.mp hy)).mp hc)), if_neg hyy]
  refine superOf_congr _ _ _ _ (fun x hx => ?_)
  simp only [Finset.sum_congr rfl hsum, hsum x hx]
  rfl

/-! ## §4. ★★★★★★ `GroverTripBody` — `GroverInit`'s ONE RESIDUAL, DISCHARGED

The fuel matches exactly: `GroverTripBody` states the body at `elabAt … 29 …`, §2/§3 at
`fu + 14`, so `fu := 15`.  Nothing is unrolled and no parameter is instantiated. -/

theorem grover_tripBody_holds : GroverTripBody := by
  intro dim n k s anc rec hW i _hi C hC α
  have hn2 := hW.hn
  have hancW := hW.hanc
  have hrecW := hW.hrec
  have hdimW := hW.hdim
  obtain ⟨C', hC', hval⟩ :=
    iterate_lowering_obeys_l1Update (dim := dim) (by omega) []
      (("t", 0 + i) :: groverEnv n k s anc rec) (groverEnv n k s anc rec)
      15 0 n s anc rfl rfl rfl hn2 hancW (by omega) hW.hs α
  have hCC : C' = C := Option.some.inj (hC'.symm.trans hC)
  subst hCC
  exact hval

/-! ## §5. ★★★★★★★ `grover_S` — THE SHIPPED `def`, UNEDITED -/

theorem grover_S_holds : Exercise.Spec.Grover.grover_S :=
  grover_S_of_tripBody grover_tripBody_holds

/-! ## §6. ★ THE SLOT PIN — GROVER AT 5 OF 6, AS A TYPE

`groverSpec` applied with `hW`, `hS`, `hA`, `hRd`, `hN` ALL SUPPLIED BY NAME.  The single
remaining hypothesis is `hRsym : grover_R_count_symbolic`, which `Grover.lean` §8 records as FALSE
at `rknown := []` and deliberately keeps that way.  If any of the five were a weakened restatement
this would be a type error. -/

noncomputable def groverSpec_modulo_R_symbolic
    (hRsym : Exercise.Spec.Grover.grover_R_count_symbolic) : Exercise.Spec.GadgetSpec :=
  Exercise.Spec.Grover.groverSpec
    Exercise.Spec.Grover.grover_W_holds
    grover_S_holds
    Exercise.Spec.GroverAncilla.grover_A_holds
    hRsym
    Exercise.Spec.Grover.grover_R_depth_holds
    Exercise.Spec.Grover.grover_N_holds

/-- …and the record carries THE program, not a lookalike. -/
theorem groverSpec_modulo_R_symbolic_prog
    (hRsym : Exercise.Spec.Grover.grover_R_count_symbolic) :
    (groverSpec_modulo_R_symbolic hRsym).prog = Exercise.Programs.grover := rfl

/-- …and the `S` field really is the discharged one. -/
theorem groverSpec_modulo_R_symbolic_S_is_holds
    (hRsym : Exercise.Spec.Grover.grover_R_count_symbolic) :
    (groverSpec_modulo_R_symbolic hRsym).S_holds = grover_S_holds := rfl

/-! ## §7. CONTROLS -/

/-- ★ CONTROL 1 — `grover_S_holds` IS the shipped `def`, not a restatement. -/
theorem control_S_is_the_shipped_def : Exercise.Spec.Grover.grover_S := grover_S_holds

/-- ★ CONTROL 2 — the trip body's `∀ C, … = some C → …` premise is REALLY met: at every `W`
    admitted point the trip body lowers, so `grover_tripBody_holds` is not refusal-satisfiable. -/
theorem control_trip_body_premise_is_met (dim n k s anc rec i : Nat) :
    ∃ Cb : BaseCom dim,
      (elabAt groverGenv [] 29 (("t", 0 + i) :: groverEnv n k s anc rec)
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ Exercise.Programs.groverDiffusion)).toBaseCom [] dim (groverEnv n k s anc rec) 0
        = some Cb :=
  Exercise.Spec.GroverInit.control_trip_body_lowers n k s anc rec i

/-- ★ CONTROL 3 — the `dim` bound §1 weakened IS strictly weaker, and `GroverW` supplies it while
    NOT supplying the strict one: at `n = 2, anc = 2, rec = 2, dim = 4` `GroverW` holds, the
    non-strict bound holds, and the strict bound `anc + n < dim` FAILS.  That is why §1 exists. -/
theorem control_the_strict_dim_bound_is_not_supplied_by_W :
    GroverW 4 2 1 3 2 2 ∧ (0 + 2 + 2 ≤ 4) ∧ ¬ (0 + 2 + 2 < 4) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- ★ CONTROL 4 — `grover_S` at the `n = 2` corner the strict bound excluded.  `dim = 4`,
    `n = 2`, `anc = 2`, `rec = 2` is a `GroverW` point, and `S` holds there. -/
theorem control_S_at_the_excluded_corner (k s : Nat) (hs : s < 4) (C : BaseCom 4)
    (hC : (elabAt groverGenv [] (groverFuel (groverEnv 2 k s 2 2)) (groverEnv 2 k s 2 2)
            groverProg).toBaseCom [] 4 (groverEnv 2 k s 2 2) 0 = some C) :
    readsProb 4 2 2 s (c_eval C (pureOf 4 (fun _ => false)))
      = ((groverProb 2 k : ℝ) : ℂ) := by
  have hW : GroverW 4 2 k s 2 2 :=
    ⟨by norm_num, by simpa using hs, by norm_num, by norm_num, by norm_num⟩
  exact grover_S_holds 4 (groverEnv 2 k s 2 2) ⟨2, k, s, 2, 2, rfl, hW⟩ C hC 2 k s 2 2 rfl hW

/-- ★★★ CONTROL 5 — **THE CLAIM HAS A VALUE, AND IT IS NOT REFUSAL-SATISFIABLE.**  At the
    `grover_W_is_inhabited` point (`dim = 6`, `n = 2`, `k = 1`, `s = 3`, `anc = 2`, `rec = 4`) the
    program's OWN lowering EXISTS (from `grover_W_holds`, not assumed) and the record band reads
    the marked string `3` with probability EXACTLY `1`.  No hypothesis, no `∀ C … → …` escape. -/
theorem control_grover_finds_the_marked_string_with_certainty :
    ∃ C : BaseCom 6,
      (elabAt groverGenv [] (groverFuel (groverEnv 2 1 3 2 4)) (groverEnv 2 1 3 2 4)
          groverProg).toBaseCom [] 6 (groverEnv 2 1 3 2 4) 0 = some C
      ∧ readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = 1 := by
  have hW : GroverW 6 2 1 3 2 4 := Exercise.Spec.Grover.grover_W_is_inhabited.1
  obtain ⟨⟨C, hC, _⟩, _⟩ :=
    Exercise.Spec.Grover.grover_W_holds 6 (groverEnv 2 1 3 2 4) ⟨2, 1, 3, 2, 4, rfl, hW⟩
  refine ⟨C, hC, ?_⟩
  have h1 : groverProb 2 1 = 1 := by
    rw [Exercise.Spec.Grover.L3.groverProb_eq_sq (by norm_num) 1,
      Exercise.Spec.Grover.L3.groverAmp_two_one]
    norm_num
  rw [grover_S_holds 6 (groverEnv 2 1 3 2 4) ⟨2, 1, 3, 2, 4, rfl, hW⟩ C hC 2 1 3 2 4 rfl hW, h1]
  norm_num

#print axioms mcz_gadget_basisAct_le
#print axioms iterate_lowering_is_the_L1_matrix_product_le
#print axioms iterate_lowering_obeys_l1Update
#print axioms grover_tripBody_holds
#print axioms grover_S_holds
#print axioms groverSpec_modulo_R_symbolic
#print axioms control_S_at_the_excluded_corner
#print axioms control_grover_finds_the_marked_string_with_certainty

end Exercise.Spec.GroverSClose

#verify_clean Exercise.Spec.GroverSClose.mcz_gadget_basisAct_le
#verify_clean Exercise.Spec.GroverSClose.iterate_lowering_is_the_L1_matrix_product_le
#verify_clean Exercise.Spec.GroverSClose.iterate_lowering_obeys_l1Update
#verify_clean Exercise.Spec.GroverSClose.grover_tripBody_holds
-- ★★★ the headline: the type of this one IS the shipped `Exercise.Spec.Grover.grover_S`.
#verify_clean Exercise.Spec.GroverSClose.grover_S_holds
-- ★ the slot pin: five of six `groverSpec` hypotheses supplied by name.
#verify_clean Exercise.Spec.GroverSClose.groverSpec_modulo_R_symbolic
#verify_clean Exercise.Spec.GroverSClose.groverSpec_modulo_R_symbolic_prog
#verify_clean Exercise.Spec.GroverSClose.groverSpec_modulo_R_symbolic_S_is_holds
#verify_clean Exercise.Spec.GroverSClose.control_S_is_the_shipped_def
#verify_clean Exercise.Spec.GroverSClose.control_trip_body_premise_is_met
#verify_clean Exercise.Spec.GroverSClose.control_the_strict_dim_bound_is_not_supplied_by_W
#verify_clean Exercise.Spec.GroverSClose.control_S_at_the_excluded_corner
#verify_clean Exercise.Spec.GroverSClose.control_grover_finds_the_marked_string_with_certainty
