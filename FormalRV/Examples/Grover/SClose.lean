/-
  FormalRV.Examples.Grover.SClose — ★★★★★★ **`grover_S` IS DISCHARGED.  GROVER IS 5 OF 6.**

  `grover_S_holds : FormalRV.Examples.Grover.Spec.grover_S` — the SHIPPED `def`, unedited: from `|0…0⟩`,
  after `k` iterations, the probability the record band reads `s` is EXACTLY `sin²((2k+1)θ)`,
  ∀ `dim`, ∀ `n k s anc rec`, on the program's OWN lowering.

  THE CHAIN, all landed this session:
    L1  circuit ⟶ state       `GroverIterate`, unconditional via `GroverBandSpan.bandSpan_holds`
    L2  state ⟶ amplitudes    `GroverL2`   (the `rawStep` recurrence — its cited source file
                               `L2_recurrence.lean` never existed, so it had to be PROVED)
    L3  amplitudes ⟶ closed   `GroverClosedForm.groverProb_eq_sq`
    READ the Born read-off    `GroverRead`
    INIT initial state+k-loop `FormalRV.Examples.Grover.Init.grover_S_of_tripBody` (reduces `grover_S` to ONE hypothesis)
    BRIDGE lowering = matrix  `GroverBridge` (via the shipped `comUnitary`/`c_eval_of_comUnitary`)
  and this file composes BRIDGE with L1 to discharge that last hypothesis.

  ⚠⚠ THE MISMATCH §1–§3 EXIST FOR IS **GONE AS OF 2026-08-18** — AND THIS BLOCK USED TO SAY THE
  OPPOSITE.  It read: *"`GroverBridge` required the STRICT `base + anc + n < dim`; `GroverW`
  supplies only `anc + (n−2) + n ≤ dim`, which degenerates at `n = 2`
  (`control_the_strict_dim_bound_is_not_supplied_by_W` exhibits `GroverW 4 2 1 3 2 2` holding while
  `0+2+2 < 4` is false)."*  That was true, and is now false: when the record band moved to
  `[rec+n, rec+2n)`, `GroverW.hdim` became `rec + n + n ≤ dim`, which with `hrec` and `hn` gives
  `anc + n + 2 ≤ dim` — the strict bound, beaten by two.  `groverW_supplies_the_strict_dim_bound`
  proves it and `groverW_beats_the_strict_bound_by_two` measures the slack; the degenerate corner
  is not merely unwitnessed but IMPOSSIBLE (§7 CONTROL 3 carries the argument).
  ★ `grover_S` itself is untouched — `control_S_is_the_shipped_def` pins the type, and
  `control_S_at_the_sharp_two_qubit_point` exhibits `S` at the `n = 2` point `W` admits.

  ⚠ FOLLOW-UP THE OWNER SHOULD TAKE, NOW CHEAPER: §1–§3 are duplicates existing only to relax `<`
  to `≤`, and nothing needs that relaxation any more — the SHIPPED strict-bound theorems in
  `GroverDiffusion.lean` (`mcz_gadget_basisAct`, `midSpecOffBandZero_mcz`,
  `midSpecOffBandZero_forall_n`, `grover_iterate_mcz_forall_n`) and `GroverBridge.lean` (both
  `grover_iterate_lowering_is_the_L1_*`) apply directly, feeding them
  `groverW_supplies_the_strict_dim_bound`.  So §1–§3 can be DELETED without touching either file,
  where the old plan needed a bound change in both.  Not done here: this commit is the record
  convention, and re-plumbing the main chain is a separate, reviewable change.
-/
/-
  FormalRV.Examples.Grover.SClose — ★★★★★★ `grover_S` IS A THEOREM.

  `FormalRV.Examples.Grover.Init.grover_S_of_tripBody` reduces the SHIPPED `grover_S` to ONE hypothesis,
  `GroverTripBody`.  `GroverBridge.grover_iterate_lowering_is_the_L1_matrix_product` proves, about
  the SAME term, that the trip body's lowering IS L1's matrix product, and
  `GroverBandSpan.bandSpan_holds` makes L1's amplitude law unconditional.  This file composes them.

  ⚠ THE `dim` HYPOTHESIS — HISTORY, NOT A LIVE GAP.  The bridge is stated at
  `base + anc + n < dim` (STRICT), inherited from `FormalRV.Examples.Grover.Mcz.mcz_gadget_basisAct`.  `GroverW` used
  to give only `anc + (n−2) + n ≤ dim`, and at `n = 2` those differed (`anc + 2 ≤ dim` vs
  `anc + 2 < dim`) — the gap `GroverAssembly.lean` §4 records.  §1 below re-derives
  `mcz_gadget_basisAct` at `base + anc + n ≤ dim`; the proof is the shipped one, unchanged — only
  the `omega` side conditions are re-discharged, and each of them (`off + 1 < dim` on the `CZ`
  arm, `off + anc + (n−3) < dim` on the AND-chain arm) is strictly weaker than what was assumed.
  ⚠⚠ SINCE 2026-08-18 `GroverW.hdim` IS `rec + n + n ≤ dim` AND IT IMPLIES THE STRICT BOUND
  (`groverW_supplies_the_strict_dim_bound`), so §1–§3 no longer close a gap — see the block above.
  NOTHING IS WEAKENED: `grover_S` is the shipped `def`, unedited.
-/
import FormalRV.Examples.Grover.Init
import FormalRV.Examples.Grover.Bridge
import FormalRV.Examples.Grover.BandSpan
import FormalRV.Examples.Grover.Ancilla
import FormalRV.Examples.Grover.Depth
-- ★ §8 below reuses `FormalRV.Examples.DJ.Spec`'s TWO generic `Cost`-fold lemmas (`foldl_const_cliff`,
-- `foldl_guard_cost`) rather than re-deriving them; `FormalRV/QParamSpec/MeasAdderResource.lean`
-- consumes the same pair for the same purpose.  ONE cost calculus, three lanes.
import FormalRV.Examples.DJ.GadgetSpec
import FormalRV.Verifier.ProofGate
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Examples.Grover.SClose

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary c_eval_of_comUnitary)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParam.Ex1 (bandMat bandAssign)
open FormalRV.Examples.Grover.Spec
open FormalRV.Examples.Grover.Spec.L1
open FormalRV.Examples.Grover.Spec.L2
open FormalRV.Examples.Grover.Mcz
open FormalRV.Examples.Grover.Init
open FormalRV.Examples.Grover.Bridge (LowersTo lowersTo_seq lowersTo_groverOracle lowersTo_groverDiffusion)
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
            ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)).toBaseCom aenv dim envL base = some C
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
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion))
      ((bandMat dim base n
          * (maskMat dim base (fun _ => false) n * uc_eval Um
              * maskMat dim base (fun _ => false) n)
          * bandMat dim base n)
        * (maskMat dim base (Nat.testBit s) n * uc_eval Uo
            * maskMat dim base (Nat.testBit s) n)) := by
    rw [FormalRV.QParam.elab_seq]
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
            ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)).toBaseCom aenv dim envL base = some C
      ∧ c_eval C (superOf dim (Finset.range (2 ^ n)) α (bandAssign base n))
          = superOf dim (Finset.range (2 ^ n)) (l1Update n s α) (bandAssign base n) := by
  obtain ⟨C, U, Dorc, Dmcz, hC, hU, ⟨mark, hact, hone⟩, hspec, hUval⟩ :=
    iterate_lowering_is_the_L1_matrix_product_le (dim := dim) hd aenv env envL
      fu base n s anc hn hs hanc h2 hna hdim hsn
  refine ⟨C, hC, ?_⟩
  have hkey := grover_iterate_on_superOf_clean
    FormalRV.Examples.Grover.Spec.L1.BandSpanProof.bandSpan_holds dim base n (by omega) (Nat.testBit s)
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

theorem grover_S_holds : FormalRV.Examples.Grover.Spec.grover_S :=
  grover_S_of_tripBody grover_tripBody_holds

/-! ## §6. ★ THE SLOT PIN — FIVE OF SIX SUPPLIED BY NAME, AS A TYPE

`groverSpec` applied with `hW`, `hS`, `hA`, `hRd`, `hN` ALL SUPPLIED BY NAME.  If any of the five
were a weakened restatement this would be a type error.

⚠⚠ **THIS BLOCK USED TO SAY THE SIXTH WAS FALSE, AND IT WAS WRONG.**  It read: *"The single
remaining hypothesis is `hRsym : grover_R_count_symbolic`, which `Grover.lean` §8 records as FALSE
at `rknown := []` and deliberately keeps that way."*  §8 of THIS file proves `grover_R_holds :
FormalRV.Examples.Grover.Spec.grover_R_count_symbolic` — the shipped `def`, unedited, at `rknown := []` — and §9 assembles
`groverSpecFull`, a `GadgetSpec` with ZERO hypotheses.  ★ `groverSpec_modulo_R_symbolic` is KEPT
rather than deleted: it is the type-level evidence that the other five slots were filled
independently of the sixth, which `groverSpecFull` alone no longer shows. -/

noncomputable def groverSpec_modulo_R_symbolic
    (hRsym : FormalRV.Examples.Grover.Spec.grover_R_count_symbolic) : FormalRV.QParamSpec.GadgetSpec :=
  FormalRV.Examples.Grover.Spec.groverSpec
    FormalRV.Examples.Grover.Spec.grover_W_holds
    grover_S_holds
    FormalRV.Examples.Grover.Ancilla.grover_A_holds
    hRsym
    FormalRV.Examples.Grover.Spec.grover_R_depth_holds
    FormalRV.Examples.Grover.Spec.grover_N_holds

/-- …and the record carries THE program, not a lookalike. -/
theorem groverSpec_modulo_R_symbolic_prog
    (hRsym : FormalRV.Examples.Grover.Spec.grover_R_count_symbolic) :
    (groverSpec_modulo_R_symbolic hRsym).prog = FormalRV.QParamSpec.Programs.grover := rfl

/-- …and the `S` field really is the discharged one. -/
theorem groverSpec_modulo_R_symbolic_S_is_holds
    (hRsym : FormalRV.Examples.Grover.Spec.grover_R_count_symbolic) :
    (groverSpec_modulo_R_symbolic hRsym).S_holds = grover_S_holds := rfl

/-! ## §7. CONTROLS -/

/-- ★ CONTROL 1 — `grover_S_holds` IS the shipped `def`, not a restatement. -/
theorem control_S_is_the_shipped_def : FormalRV.Examples.Grover.Spec.grover_S := grover_S_holds

/-- ★ CONTROL 2 — the trip body's `∀ C, … = some C → …` premise is REALLY met: at every `W`
    admitted point the trip body lowers, so `grover_tripBody_holds` is not refusal-satisfiable. -/
theorem control_trip_body_premise_is_met (dim n k s anc rec i : Nat) :
    ∃ Cb : BaseCom dim,
      (elabAt groverGenv [] 29 (("t", 0 + i) :: groverEnv n k s anc rec)
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)).toBaseCom [] dim (groverEnv n k s anc rec) 0
        = some Cb :=
  FormalRV.Examples.Grover.Init.control_trip_body_lowers n k s anc rec i

/-- ★★ CONTROL 3 — ⚠⚠ **THIS CONTROL USED TO ASSERT THE OPPOSITE, AND IT WAS RIGHT AT THE TIME.**

    It read: *"`GroverW` supplies the non-strict bound while NOT supplying the strict one — at
    `GroverW 4 2 1 3 2 2` the strict `anc + n < dim` FAILS.  That is why §1 exists."*  That point
    is no longer `W`-admitted.  When the record band moved to `[rec+n, rec+2n)` (2026-08-18),
    `GroverW.hdim` became `rec + n + n ≤ dim`, and together with `hrec : anc + (n−2) ≤ rec` and
    `hn : 2 ≤ n` it now forces `anc + 3n − 2 ≤ dim`, hence `anc + n + 2 ≤ dim` — the strict bound,
    with two wires to spare.  There is NO `W`-admitted corner where the two bounds differ: the
    search is closed, not merely unlucky, because `dim = anc + n` with `rec + 2n ≤ dim` and
    `anc + (n−2) ≤ rec` gives `n ≤ 1`, contradicting `hn`.

    ⇒ It is REPLACED by its own negation, proved, rather than deleted: what the file needs on
    record is the relationship between `W` and the bridge's hypothesis, and the relationship
    changed.  ★ CONSEQUENCE: §1–§3 — which exist ONLY to re-prove the shipped theorems with `<`
    relaxed to `≤` — are now redundant scaffolding.  The shipped strict-bound versions in
    `GroverDiffusion.lean` / `GroverBridge.lean` apply directly at every `W`-admitted point, via
    this theorem.  Collapsing them is the header's FOLLOW-UP, now with a one-line justification
    instead of a bound change in two frozen files; it is deliberately NOT done in this commit,
    which is about the record convention. -/
theorem groverW_supplies_the_strict_dim_bound (dim n k s anc rec : Nat)
    (hW : GroverW dim n k s anc rec) : anc + n < dim := by
  have hn := hW.hn
  have hrec := hW.hrec
  have hdim := hW.hdim
  omega

/-- ★ …and the gap it closes is not one wire but two, which is what makes the `n = 2` degeneracy
    the old control turned on impossible rather than merely unwitnessed. -/
theorem groverW_beats_the_strict_bound_by_two (dim n k s anc rec : Nat)
    (hW : GroverW dim n k s anc rec) : anc + n + 2 ≤ dim := by
  have hn := hW.hn
  have hrec := hW.hrec
  have hdim := hW.hdim
  omega

/-- ★ CONTROL 4 — `grover_S` at the `n = 2` corner, on real numbers.

    ⚠ This control used to be titled *"the corner the strict bound excluded"* and sat at
    `dim = 4`.  With CONTROL 3 flipped there is no excluded corner, so the claim is restated at
    the sharp `n = 2` point `W` actually admits — `dim = 6, anc = 2, rec = 2`, which is
    `FormalRV.Examples.Grover.Spec.grover_W_is_inhabited`'s own configuration.  The band it reads is `[rec+n, rec+2n)`
    = `[4,6)`, so `readsProb`'s base is `4`, not `rec`. -/
theorem control_S_at_the_sharp_two_qubit_point (k s : Nat) (hs : s < 4) (C : BaseCom 6)
    (hC : (elabAt groverGenv [] (groverFuel (groverEnv 2 k s 2 2)) (groverEnv 2 k s 2 2)
            groverProg).toBaseCom [] 6 (groverEnv 2 k s 2 2) 0 = some C) :
    readsProb 6 4 2 s (c_eval C (pureOf 6 (fun _ => false)))
      = ((groverProb 2 k : ℝ) : ℂ) := by
  have hW : GroverW 6 2 k s 2 2 :=
    GroverW.mk (by norm_num) (by simpa using hs) (by norm_num) (by norm_num) (by norm_num)
  exact grover_S_holds 6 (groverEnv 2 k s 2 2) ⟨2, k, s, 2, 2, rfl, hW⟩ C hC 2 k s 2 2 rfl hW

/-- ★★★ CONTROL 5 — **THE CLAIM HAS A VALUE, AND IT IS NOT REFUSAL-SATISFIABLE.**  At the
    `grover_W_is_inhabited` point (`dim = 6`, `n = 2`, `k = 1`, `s = 3`, `anc = 2`, `rec = 2`) the
    program's OWN lowering EXISTS (from `grover_W_holds`, not assumed) and the record band reads
    the marked string `3` with probability EXACTLY `1`.  No hypothesis, no `∀ C … → …` escape.

    ⚠ `rec` MOVED 4 → 2 (2026-08-18) to stay on `grover_W_is_inhabited`'s own configuration under
    the new `hdim`; the READ base is unchanged at `4` because it is now `rec + n = 2 + 2`, where
    it used to be `rec = 4`.  The band read, the value and the certainty are identical — only the
    parameter that names the band moved. -/
theorem control_grover_finds_the_marked_string_with_certainty :
    ∃ C : BaseCom 6,
      (elabAt groverGenv [] (groverFuel (groverEnv 2 1 3 2 2)) (groverEnv 2 1 3 2 2)
          groverProg).toBaseCom [] 6 (groverEnv 2 1 3 2 2) 0 = some C
      ∧ readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = 1 := by
  have hW : GroverW 6 2 1 3 2 2 := FormalRV.Examples.Grover.Spec.grover_W_is_inhabited.1
  obtain ⟨⟨C, hC, _⟩, _⟩ :=
    FormalRV.Examples.Grover.Spec.grover_W_holds 6 (groverEnv 2 1 3 2 2) ⟨2, 1, 3, 2, 2, rfl, hW⟩
  refine ⟨C, hC, ?_⟩
  have h1 : groverProb 2 1 = 1 := by
    rw [FormalRV.Examples.Grover.Spec.L3.groverProb_eq_sq (by norm_num) 1,
      FormalRV.Examples.Grover.Spec.L3.groverAmp_two_one]
    norm_num
  rw [grover_S_holds 6 (groverEnv 2 1 3 2 2) ⟨2, 1, 3, 2, 2, rfl, hW⟩ C hC 2 1 3 2 2 rfl hW, h1]
  norm_num

/-! ## §8. ★★★★★★ `grover_R_count_symbolic` — DISCHARGED.  **GROVER IS 6 OF 6.**

⚠⚠ **THE THREE PROSE LINES IN `Grover.lean` THAT CALL THIS OBLIGATION "FALSE" ARE STALE AND ARE
REFUTED BY `grover_R_holds` BELOW** (`Grover.lean:1748`, `Grover.lean:2294`, and §6 of this file as
it read before this commit).  They date from BEFORE the `.inv` widening of 2026-08-17, when
`Circ.costSym` REFUSED Grover's uncompute and there was no `ce` at all — `Grover.lean` §7's own
`grover_symbolic_cost_is_available` already recorded the reversal and §8's docstring already said
"it is now REACHABLE there"; only the three downstream sentences were never updated.  Nothing is
weakened here: `grover_R_count_symbolic` is the SHIPPED `def`, unedited, at `rknown := []`, and
`groverRcount`'s `∀ n k s anc rec, 2 ≤ n` is intact — which is exactly the quantifier
`Grover.lean` §8 names as "the only thing standing between this record and" a green-but-content-free
`R_holds`.  ⚠ `rknown` is NOT moved: this proof is at `rknown := []`, the honest point.

★ **THE PROOF SHAPE IS `MeasAdderResource`'s, NOT A NEW COST CALCULUS.**  Same four steps, same two
imported fold lemmas:

  1. `grover_costSym_eq` — the shipped walk `Circ.costSym` on the shipped object
     `Circ.pevalAt groverGenv [] [] 64 groverProg`, written out and pinned by `rfl`.  It is the
     auditable record of what the `R`-side object IS: three `sum`s over `n` per diffusion, one
     `sum` over `k`, two `iteE (nonzero (n−2))` (the oracle's `mcz` and the diffusion's), two
     `iteE (testBit s i)` X-masks, four `sum "j" 1 (n−2)` AND-chain legs and two `crzAt 0`.
     ⚠ Delete `Circ.costSym` and the term below means nothing — it is an OUTPUT, not a model.
  2. `mczCE_eval` — ★★ **ONE closed form covers BOTH branches of the compile-time `ite`.**  At
     `n ≥ 3` the chain, the phase kick and the reversed uncompute are all live and cost
     `14(n−2)` T / `2(n−2)` Toffoli / `3` Clifford; at `n = 2` the `iteE` takes the chain-free
     `CZ` branch and `14·0 = 0` by the SAME ℕ-truncation.  That the two meet is the theorem —
     the `CostExpr` mirror of `Grover.lean` §13's `mcz_cost`.
  3. `hBandCE_eval` / `recCE_eval` / `xMaskCE_eval` — the constant-body and masked-body folds, via
     `FormalRV.Examples.DJ.Spec.foldl_const_cliff` and `FormalRV.Examples.DJ.Spec.foldl_guard_cost`.  The mask's `filter` length is LITERALLY
     `FormalRV.Examples.Grover.Spec.zeroBits`, which is why `R` is not blind to the marked string.
  4. `iterCE_eval` — the `k`-loop body is INDEX-INDEPENDENT, so the outer `sum "t"` is a constant
     fold.  ⚠ The body is evaluated at `("t", 0+j) :: groverEnv …` while the bounds are read at the
     OUTER environment: the same two-environment split `Grover.lean` §13's `costN_env_irrel`
     handles, and here it is discharged by `rfl` because the binder `"t"` is not `"n"`, `"k"` or
     `"s"`.

⚠ **NOTHING BELOW MENTIONS `BaseCom`, `c_eval`, `pureOf` OR A MATRIX.**  `R` stays an independent
column, exactly as `SPEC_NORM.md` §5 requires. -/

/-- The `mcz` sub-expression, shared verbatim by the oracle and the diffusion. -/
private def mczCE : CostExpr :=
  .iteE (.nonzero (.sub (.var "n") (.lit 2)))
    (.add
      (.add (.lit { t := 7, toff := 1 })
            (.sum "j" (.lit 1) (.sub (.var "n") (.lit 2)) (.lit { t := 7, toff := 1 })))
      (.add (.crzAt (.lit 0))
        (.add (.sum "j" (.lit 1) (.sub (.var "n") (.lit 2)) (.lit { t := 7, toff := 1 }))
              (.lit { t := 7, toff := 1 }))))
    (.crzAt (.lit 0))

/-- The oracle's X-mask band: one `X` on every wire where the marked string reads `0`. -/
private def xMaskCE : CostExpr :=
  .sum "i" (.lit 0) (.var "n")
    (.iteE (.testBit (.var "s") (.var "i")) (.lit ({} : Cost)) (.lit { cliff := 1 }))

/-- An `H` band (or an `X` band) over the input register. -/
private def hBandCE : CostExpr := .sum "i" (.lit 0) (.var "n") (.lit { cliff := 1 })

/-- The record band: `Circ.mzInto` per released qubit — ONE measurement and ONE Clifford. -/
private def recCE : CostExpr :=
  .sum "i" (.lit 0) (.var "n") (.add (.lit { meas := 1 }) (.lit { cliff := 1 }))

/-- One Grover iteration: oracle (`X`-mask ⨾ `mcz` ⨾ `X`-mask) then diffusion
    (`H` ⨾ `X` ⨾ `mcz` ⨾ `X` ⨾ `H`). -/
private def iterCE : CostExpr :=
  .add
    (.add xMaskCE (.add mczCE xMaskCE))
    (.add hBandCE (.add hBandCE (.add mczCE (.add hBandCE hBandCE))))

/-- The whole program: opening `H` band, `k` iterations, record band. -/
private def groverCE : CostExpr :=
  .add hBandCE (.add (.sum "t" (.lit 0) (.var "k") iterCE) recCE)

/-- ★ **THE SYMBOLIC COST EXPRESSION, PINNED BY `rfl`.**  Not a second cost model: the OUTPUT of
    the shipped `Circ.costSym` on the shipped `Circ.pevalAt … 64 groverProg`, at `rknown := []`. -/
theorem grover_costSym_eq :
    Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg) = some groverCE := rfl

/-- ★★ **`mcz`'s TWO BRANCHES MEET.**  `14(n−2)` T, `2(n−2)` Toffoli, `3` Clifford — at `n = 2`
    the compile-time `iteE` erases the AND chain entirely and the same formula gives `0`. -/
private theorem mczCE_eval (E : VarEnv) (m : Nat)
    (h : GExpr.eval E [] (GExpr.sub (GExpr.var "n") (GExpr.lit 2)) = m) :
    mczCE.eval E [] = { t := 14 * m, toff := 2 * m, cliff := 3 } := by
  have hl0 : GExpr.eval E [] (GExpr.lit 0) = 0 := rfl
  have hl1 : GExpr.eval E [] (GExpr.lit 1) = 1 := rfl
  have hcrz : crzCost 0 = ({ cliff := 3 } : Cost) := rfl
  cases m with
  | zero =>
      simp only [mczCE, CostExpr.eval, GPred.eval, h, hl0, hcrz]
      norm_num
  | succ m' =>
      simp only [mczCE, CostExpr.eval, GPred.eval, h, hl0, hl1, hcrz]
      simp only [bne_iff_ne, ne_eq, Nat.succ_ne_zero, not_false_eq_true, if_true]
      simp only [FormalRV.Examples.DJ.Spec.foldl_const_cliff, List.length_range]
      simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- An `H`/`X` band over `n` wires costs `n` Clifford. -/
private theorem hBandCE_eval (E : VarEnv) (n : Nat)
    (h : GExpr.eval E [] (GExpr.var "n") = n) :
    hBandCE.eval E [] = { cliff := n } := by
  have hl0 : GExpr.eval E [] (GExpr.lit 0) = 0 := rfl
  simp only [hBandCE, CostExpr.eval, h, hl0, Nat.sub_zero]
  simp only [FormalRV.Examples.DJ.Spec.foldl_const_cliff, List.length_range]
  simp

/-- The record band costs `n` measurements and `n` Clifford. -/
private theorem recCE_eval (E : VarEnv) (n : Nat)
    (h : GExpr.eval E [] (GExpr.var "n") = n) :
    recCE.eval E [] = { cliff := n, meas := n } := by
  have hl0 : GExpr.eval E [] (GExpr.lit 0) = 0 := rfl
  simp only [recCE, CostExpr.eval, h, hl0, Nat.sub_zero]
  simp only [FormalRV.Examples.DJ.Spec.foldl_const_cliff, List.length_range]
  simp [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]

/-- ★ **THE X-MASK IS `zeroBits`, ON THE NOSE** — the masked fold's `filter` length is literally
    `FormalRV.Examples.Grover.Spec.zeroBits s n`, which is what makes `R` read the marked string. -/
private theorem xMaskCE_eval (E : VarEnv) (n s : Nat)
    (h : GExpr.eval E [] (GExpr.var "n") = n)
    (hs : ∀ kk : Nat, GExpr.eval (("i", 0 + kk) :: E) [] (GExpr.var "s") = s)
    (hi : ∀ kk : Nat, GExpr.eval (("i", 0 + kk) :: E) [] (GExpr.var "i") = kk) :
    xMaskCE.eval E [] = { cliff := FormalRV.Examples.Grover.Spec.zeroBits s n } := by
  have hl0 : GExpr.eval E [] (GExpr.lit 0) = 0 := rfl
  have hflip : ∀ kk : Nat,
      (if GPred.eval (("i", 0 + kk) :: E) [] (GPred.testBit (GExpr.var "s") (GExpr.var "i")) = true
        then ({} : Cost) else { cliff := 1 })
      = (if (! s.testBit kk) = true then ({ cliff := 1 } : Cost) else {}) := by
    intro kk
    simp only [GPred.eval, hs, hi]
    cases hb : s.testBit kk <;> simp
  simp only [xMaskCE, CostExpr.eval, h, hl0, Nat.sub_zero, hflip]
  simp only [FormalRV.Examples.DJ.Spec.foldl_guard_cost]
  simp only [FormalRV.Examples.Grover.Spec.zeroBits]
  simp

/-- ★★ **ONE ITERATION**, at abstract `n = m + 2` and abstract `s`: `28(n−2)` T, `4(n−2)` Toffoli,
    `4n + 2·zeroBits(s,n) + 6` Clifford.  Both `mcz`s, both X-masks, four bands. -/
private theorem iterCE_eval (E : VarEnv) (m s : Nat)
    (hn : GExpr.eval E [] (GExpr.var "n") = m + 2)
    (hs : ∀ kk : Nat, GExpr.eval (("i", 0 + kk) :: E) [] (GExpr.var "s") = s)
    (hi : ∀ kk : Nat, GExpr.eval (("i", 0 + kk) :: E) [] (GExpr.var "i") = kk) :
    iterCE.eval E []
      = { t := 28 * m, toff := 4 * m,
          cliff := 4 * (m + 2) + 2 * FormalRV.Examples.Grover.Spec.zeroBits s (m + 2) + 6 } := by
  have hsub : GExpr.eval E [] (GExpr.sub (GExpr.var "n") (GExpr.lit 2)) = m := by
    show GExpr.eval E [] (GExpr.var "n") - 2 = m
    rw [hn]; omega
  have hadd : ∀ a b : CostExpr,
      CostExpr.eval E [] (CostExpr.add a b)
        = CostExpr.eval E [] a + CostExpr.eval E [] b := fun _ _ => rfl
  simp only [iterCE, hadd, mczCE_eval E m hsub, hBandCE_eval E (m + 2) hn,
    xMaskCE_eval E (m + 2) s hn hs hi]
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-- ★★★★★★ **DISCHARGED — `groverSpec`'s LAST HYPOTHESIS.**  The symbolic cost of the
    loops-symbolic object EXISTS at `rknown := []`, and the ONE `CostExpr` it produces evaluates
    to `groverCost n k s` at EVERY parameter point with `2 ≤ n`, for every `k` (including `k = 0`),
    every marked string `s`, and every ancilla / record base.

    ⚠ **THE STATEMENT IS THE SHIPPED `def`, UNEDITED.**  `grover_R_count_symbolic` and the
    `groverRcount` inside it are `Grover.lean`'s, at Grover's own `rknown := []` and `rfuel := 64`;
    the `∀ n k s anc rec, 2 ≤ n` is intact.  Nothing is pinned, nothing is sliced, and the `n = 2`
    corner — where `mcz`'s compile-time branch erases the AND chain and `groverCost`'s `4k(n−2)`
    vanishes with it — is PROVED, not excluded (`mczCE_eval`, `zero` case).

    ⚠ It is also NOT the same theorem as `FormalRV.Examples.Grover.Spec.grover_R_count_holds`: that one walks
    `Circ.costN?` over the ELABORATE (loops unrolled at a concrete `env`); this one walks
    `Circ.costSym` over `Circ.pevalAt` (loops kept SYMBOLIC) and produces a single expression.
    Two objects, two walks — and they agree, which is the point. -/
theorem grover_R_holds : FormalRV.Examples.Grover.Spec.grover_R_count_symbolic := by
  refine ⟨groverCE, grover_costSym_eq, ?_⟩
  intro n k s anc rec hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hn' : GExpr.eval (groverEnv (m + 2) k s anc rec) [] (GExpr.var "n") = m + 2 := rfl
  have hk : GExpr.eval (groverEnv (m + 2) k s anc rec) [] (GExpr.var "k") = k := rfl
  have hl0 : GExpr.eval (groverEnv (m + 2) k s anc rec) [] (GExpr.lit 0) = 0 := rfl
  -- ★ THE `k`-LOOP BODY DOES NOT READ ITS OWN INDEX: the binder is `"t"`, the body reads
  --   `"n"`, `"k"`, `"s"` only, so the outer `sum` is a CONSTANT fold.
  have hbody : ∀ j : Nat,
      iterCE.eval (("t", 0 + j) :: groverEnv (m + 2) k s anc rec) []
        = { t := 28 * m, toff := 4 * m,
            cliff := 4 * (m + 2) + 2 * FormalRV.Examples.Grover.Spec.zeroBits s (m + 2) + 6 } := by
    intro j
    refine iterCE_eval _ m s rfl (fun kk => rfl) (fun kk => ?_)
    show 0 + kk = kk
    omega
  show CostExpr.eval (groverEnv (m + 2) k s anc rec) [] groverCE
      = FormalRV.Examples.Grover.Spec.groverCost (m + 2) k s
  simp only [groverCE, CostExpr.eval, hk, hl0, Nat.sub_zero]
  simp only [hBandCE_eval _ (m + 2) hn', recCE_eval _ (m + 2) hn', hbody]
  simp only [FormalRV.Examples.DJ.Spec.foldl_const_cliff, List.length_range]
  simp only [FormalRV.Examples.Grover.Spec.groverCost, Nat.add_sub_cancel,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring

/-! ## §9. ★★★★★★★ **THE RECORD IS INHABITED — `groverSpec` WITH ZERO HYPOTHESES.**

Six of six.  `groverSpecFull` is a `GadgetSpec` `def`, not a function: every field is a discharged
theorem, and if any one of the six were a weakened restatement this would be a TYPE ERROR. -/

/-- ★★★★★★★ **`GadgetSpec` FOR GROVER, FULLY INHABITED.**  No hypotheses, no `sorry`, no axiom
    beyond Lean's three. -/
noncomputable def groverSpecFull : FormalRV.QParamSpec.GadgetSpec :=
  groverSpec_modulo_R_symbolic grover_R_holds

/-- …and it carries THE program, not a lookalike. -/
theorem groverSpecFull_prog : groverSpecFull.prog = FormalRV.QParamSpec.Programs.grover := rfl

/-- …and its `R_holds` slot really is the theorem above, at `rknown := []`. -/
theorem groverSpecFull_R_is_holds : groverSpecFull.R_holds = grover_R_holds := rfl

/-- …and its `rknown` is still EMPTY — the honest point, not a pinned loop bound. -/
theorem groverSpecFull_rknown_is_empty : groverSpecFull.rknown = [] := rfl

/-- …and its `S_holds` slot is the discharged `grover_S`. -/
theorem groverSpecFull_S_is_holds : groverSpecFull.S_holds = grover_S_holds := rfl

/-- ★ TYPE-LEVEL PIN: `grover_R_holds` inhabits EXACTLY `groverSpec`'s `hRsym` slot. -/
theorem hRsym_discharged : FormalRV.Examples.Grover.Spec.grover_R_count_symbolic := grover_R_holds

#print axioms mcz_gadget_basisAct_le
#print axioms iterate_lowering_is_the_L1_matrix_product_le
#print axioms iterate_lowering_obeys_l1Update
#print axioms grover_tripBody_holds
#print axioms grover_S_holds
#print axioms groverSpec_modulo_R_symbolic
#print axioms control_S_at_the_sharp_two_qubit_point
#print axioms control_grover_finds_the_marked_string_with_certainty
#print axioms grover_costSym_eq
#print axioms grover_R_holds
#print axioms groverSpecFull

end FormalRV.Examples.Grover.SClose

#verify_clean FormalRV.Examples.Grover.SClose.mcz_gadget_basisAct_le
#verify_clean FormalRV.Examples.Grover.SClose.iterate_lowering_is_the_L1_matrix_product_le
#verify_clean FormalRV.Examples.Grover.SClose.iterate_lowering_obeys_l1Update
#verify_clean FormalRV.Examples.Grover.SClose.grover_tripBody_holds
-- ★★★ the headline: the type of this one IS the shipped `FormalRV.Examples.Grover.Spec.grover_S`.
#verify_clean FormalRV.Examples.Grover.SClose.grover_S_holds
-- ★ the slot pin: five of six `groverSpec` hypotheses supplied by name.
#verify_clean FormalRV.Examples.Grover.SClose.groverSpec_modulo_R_symbolic
#verify_clean FormalRV.Examples.Grover.SClose.groverSpec_modulo_R_symbolic_prog
#verify_clean FormalRV.Examples.Grover.SClose.groverSpec_modulo_R_symbolic_S_is_holds
#verify_clean FormalRV.Examples.Grover.SClose.control_S_is_the_shipped_def
#verify_clean FormalRV.Examples.Grover.SClose.control_trip_body_premise_is_met
#verify_clean FormalRV.Examples.Grover.SClose.groverW_supplies_the_strict_dim_bound
#verify_clean FormalRV.Examples.Grover.SClose.groverW_beats_the_strict_bound_by_two
#verify_clean FormalRV.Examples.Grover.SClose.control_S_at_the_sharp_two_qubit_point
#verify_clean FormalRV.Examples.Grover.SClose.control_grover_finds_the_marked_string_with_certainty
-- ★★★★★★ §8 — the LAST obligation.  `grover_costSym_eq` is the shipped walk's output pinned by
-- `rfl`; `grover_R_holds` is `FormalRV.Examples.Grover.Spec.grover_R_count_symbolic`, the shipped `def`, unedited.
#verify_clean FormalRV.Examples.Grover.SClose.grover_costSym_eq
#verify_clean FormalRV.Examples.Grover.SClose.grover_R_holds
#verify_clean FormalRV.Examples.Grover.SClose.hRsym_discharged
-- ★★★★★★★ §9 — the record, INHABITED WITH ZERO HYPOTHESES.
#verify_clean FormalRV.Examples.Grover.SClose.groverSpecFull
#verify_clean FormalRV.Examples.Grover.SClose.groverSpecFull_prog
#verify_clean FormalRV.Examples.Grover.SClose.groverSpecFull_R_is_holds
#verify_clean FormalRV.Examples.Grover.SClose.groverSpecFull_rknown_is_empty
#verify_clean FormalRV.Examples.Grover.SClose.groverSpecFull_S_is_holds
