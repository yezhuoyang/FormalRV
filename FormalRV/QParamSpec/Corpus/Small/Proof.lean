/-
  FormalRV.QParamSpec.Corpus.Small.Proof
  ──────────────────────────────────────
  **THE `Corpus/Small/` LANE'S `.prog` SPECS, PROVED — the `hSrc` the meta theorem assumes.**

  ★ **RESTORED HERE 2026-08-26.**  This is where the file was born.  On 2026-08-24 another session
  moved it to `FormalRV/PPM/Proofs/SmallProgSpecs.lean` — in a commit whose subject was about
  GE2021 and mentioned neither file — and `survey_basis_rows.py`'s own docstring records the cost:
  its six `_correct` theorems went UNSCANNED (`TOTAL proved 57 -> 51`, `basis 35/35 -> 34/35`) and
  the script still exited 0.  It binds all five of `Corpus/Small/90_Pauli.prog`, `91_PauliSeq`,
  `92_PauliLoop`, `93_PauliCond` and `94_PauliCall`, its namespace never stopped being
  `FormalRV.QParamSpec.Corpus.Small`, and it imports NOTHING from PPM.

  ⚠⚠ **AND WHILE IT WAS DISPLACED IT SILENTLY STOPPED COMPILING.**  `1a71a7de` added
  `err : Option SExpr := none` to `Assertion`; this file has FOURTEEN positional `⟨…⟩` Assertion
  literals, every one of which then had too few fields.  That commit's own census reported
  *"zero positional `Assertion.mk`"* — a grep cannot see a TYPE-DIRECTED `⟨…⟩`, and no aggregator
  imports this file, so nothing ever went red.  The `, none` on each is the repair; the `rfl`s
  still hold, which is the proof that `none` (an EXACT claim) is the right reading for these five
  blocks.  ⇒ **A LANE IS WHATEVER BINDS IT, NOT WHATEVER DIRECTORY IT SITS IN** — and a file no
  aggregator builds can be false for days without a red signal.

  ★★★★ WHY THIS FILE EXISTS.  `CompilerCorrect.ppmSpecSat_of_resourceLocal` takes the `.prog` triple
  as a HYPOTHESIS, on the owner's framing that *"you can directly assume the `.prog`'s specs are
  already proven"*.  For the small ladder that assumption is not needed and should not be made: the
  program is one `X`, so the source triple can simply be PROVED, and then the `.qppm` obligation
  rests on nothing at all.

  ⇒ with this, `90_Pauli` has every link discharged:

  | link | where |
  |---|---|
  | the artifact IS the compilation | `SmallPauli.pauli_artifact_is_the_compilation` |
  | the compiled channel IS the source channel | `SmallPauli.pauli_channels_agree` |
  | **the source triple** | **here** |
  | ⇒ the `.qppm` obligation | `SmallPauli.pauli_qppm_spec_holds` |

  ⚠ THE PROOF IS `Corpus/Primer/Proof.lean`'s `probe_correct`, ARM FOR ARM, with `CNOT` replaced by
  `X` and one binder instead of two.  That is deliberate: a second idiom for the same obligation is
  the duplication this repo forbids, and reusing the shipped one is also the evidence that the
  small ladder is on the SAME rail as the corpus rather than beside it.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamMeaning
-- ⚠ `GroverMcz` FOR `c_eval_embedU_pure`, and **NOT** `Corpus.Rail`.  `Corpus.Rail` pulls in
--   `QParamCompose`, which another session had open and broken (uncommitted) while this was
--   written — importing it would make this file hostage to someone else's half-finished edit.
--   Same reasoning `DJTransport.lean` records for not importing `Corpus/DJ/Proof.lean`.
import FormalRV.QParamSpec.GroverMcz
-- ★ `Corpus.Rail` FOR §9d's DRIVER (`specTriple_of_range_row`) and the `valN_*` evaluators.
--   ⚠ Earlier this session it was avoided because it pulls `QParamCompose`, which another session
--   had broken; that is resolved and the dependency is now safe.
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.Arithmetic.Correctness

namespace FormalRV.QParamSpec.Corpus.Small

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
-- ⚠ `c_eval` lives in `Framework.BaseCom`; §5's `show` names it explicitly to expose
--   `c_eval (useq a b) = c_eval b ∘ c_eval a`, which is the whole content of the sequence step.
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.CorpusRail

/-! ## §1 THE SPEC, BOUND AS THE PARSE OF THE FILE -/

qparmspec_def pauliReq from "FormalRV/QParamSpec/Corpus/Small/90_Pauli.prog" for "program"

/-! ## §2 WHAT THE FILE SAYS — each `rfl` against the parse, so these state the FILE's content -/

theorem pauli_binders : pauliReq.binders = [("v", some (.lit 2))] := rfl

/-- The `requires` column, pinned — needed to REACH the conjunction inside `SProp'.holds`. -/
theorem pauli_requires :
    pauliReq.requires
      = SProp'.and (.cmp .lt (.lit 0) (.var "n")) (.cmp .le (.var "n") (.var "dim")) := rfl

theorem pauli_assumes :
    pauliReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.one Space.q (SExpr.lit 0))), none⟩ := rfl

theorem pauli_ensures :
    pauliReq.ensures
      = some ⟨.w (.ketE ((SExpr.lit 1).xor (SExpr.var "v"))
                        (Band.one Space.q (SExpr.lit 0))), none⟩ := rfl

/-! ## §3 ★★★★★ THE TRIPLE -/

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
/-- ★★★★★ **`90_Pauli`'s PROGRAM SATISFIES THE SPEC ITS OWN FILE WRITES.**

The `ensures` is a bare writer, so the branch is `satisfiesWriter`: the output must be STABILISED by
the band projector of `|1 ⊕ v⟩_q[0]`.  `satisfiesWriter_of_support` reduces that two-sided statement
to one-sided support (the state is a pure outer product, hence Hermitian), and
`gate_x_acts_on_basis` supplies the action.

★ `1 ⊕ v` is the file's spelling; `gate_x_acts_on_basis` produces `!(f 0)`.  `Nat.testBit_xor` plus
`Bool.true_xor` is the whole reconciliation. -/
theorem pauli_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (h0 : 0 < dim) :
    specTriple pauliReq de fuel c dim (Com.embedU (BaseUCom.X 0)) := by
  unfold specTriple
  rw [pauli_binders]
  intro jv hjv
  show (match pauliReq.assumes, pauliReq.ensures with
        | some pre, some post => _
        | _, _ => False)
  rw [pauli_assumes, pauli_ensures]
  simp only [Assertion.asWriter, underBinders, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ (by rfl)]
  set cc := c.withVar "v" (jv : ℂ) with hcc
  set g := basisOf de fuel cc
      (Writer.ketE (SExpr.var "v") (Band.one Space.q (SExpr.lit 0))) (fun _ => false) with hg
  rw [c_eval_embedU_pure]
  have hact : uc_eval (BaseUCom.X 0 : BaseUCom dim) * f_to_vec dim g
      = f_to_vec dim (update g 0 (!g 0)) := by
    rw [← Gate.toUCom_X dim 0]
    exact gate_x_acts_on_basis dim 0 h0 g
  rw [hact]
  refine satisfiesWriter_of_support _ _ _ _ _ _ (outer_conjTranspose _) ?_
  show Writer.proj de fuel cc dim _ * _ = _
  rw [writer_ketE_is_padBand]
  have hw0 : Band.wires de fuel cc (Band.one Space.q (SExpr.lit 0)) = [0] := by
    simp [Band.wires, toN, toI, SExpr.evalF]
  rw [hw0]
  simp only [padBand, List.zipIdx, List.foldl, one_mul]
  set G := update g 0 (!g 0) with hG
  -- the input wire value, read off the assignment the writer builds
  have hgv : g 0 = Nat.testBit (toN (SExpr.evalF de fuel cc (SExpr.var "v"))) 0 := by
    simp [hg, basisOf, writeBits, Band.wires, toN, toI, SExpr.evalF, List.zipIdx, setAt]
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  -- ⚠ THE BIT FACT, FACTORED OUT.  `Nat.testBit_xor` is stated with `^^^` while the goal carries
  --   `Nat.xor`; they are the same function but `rw` is syntactic, so the `show … from rfl` is what
  --   lets the mathlib lemma fire at all.
  have hx : ∀ x : Nat, (Nat.xor 1 x).testBit 0 = !x.testBit 0 := by
    intro x
    rw [show Nat.xor 1 x = 1 ^^^ x from rfl, Nat.testBit_xor]
    simp
  -- …and the OUTPUT wire value is the file's `1 ⊕ v`
  have e0 : G 0
      = Nat.testBit (toN (SExpr.evalF de fuel cc ((SExpr.lit 1).xor (SExpr.var "v")))) 0 := by
    have hG0 : G 0 = !(g 0) := by simp [hG, update]
    rw [hG0, hgv]
    simp only [SExpr.evalF, rt]
    exact (hx _).symm
  rw [← e0]
  -- ★ the band projector for wire 0 FIXES the evolved basis state.  ⚠ `f_to_vec_proj_eq` is a
  --   VECTOR statement, so the outer product is peeled with `mul_assoc` first; and `BaseUCom.proj`
  --   is `pad_u … (bool_to_matrix …)` only up to unfolding, which `rw` will not do on its own.
  rw [← Matrix.mul_assoc,
      show pad_u dim 0 (BaseUCom.bool_to_matrix (G 0)) = BaseUCom.proj 0 dim (G 0) from rfl,
      f_to_vec_proj_eq dim 0 h0 _ G rfl]

/-! ## §4 ⚠ THE PRECONDITION GIVES `0 < dim`, AND `pauli_correct` NEEDS IT

`specTriple` is stated at every `dim`, but the `X` action needs wire `0` to EXIST.  The file's own
`requires` supplies it — `0 < n ∧ n ≤ dim` — so this is not an extra assumption, it is the block's
precondition being read.

⚠ THE BINDER PREFIX HAS TO BE INSTANTIATED FIRST.  `SpecBlock.pre` wraps `requires` in
`underBinders`, so the hypothesis is `∀ v < 2, …` and the conjunction is only reachable after
picking a `v`.  `v = 0` is admissible because the bound is the literal `2`. -/
theorem pauli_pre_gives_dim_pos (de : DefEnv) (fuel : Nat) (dim : Nat) (e : List (String × ℂ))
    (h : pauliReq.pre de fuel { vars := ("dim", ((dim : ℕ) : ℂ)) :: e }) : 0 < dim := by
  unfold SpecBlock.pre at h
  rw [pauli_binders] at h
  have h0 := h 0 (by simp [toN, toI, SExpr.evalF])
  simp only [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar] at h0
  obtain ⟨hn, hnd⟩ := h0
  simp [SProp'.holds, SExpr.evalF, Ctx.lookupVar, toI] at hn hnd
  omega

/-! ## §5 ★★★★ RUNG 2 — `91_PauliSeq`, THE SPEC OF A **SEQUENCE**

★ The obligation is now a TENSOR of two band writers, and the channel is a `Com.useq`.  `c_eval` is
functorial over `useq`, so the two gate actions compose by rewriting twice — the spec-level image of
`ExactLowering.cEq_useq`.

⚠ TWO DIFFERENT WIRES, so `1 < dim` as well as `0 < dim`; the file's `requires 1 < n ∧ n ≤ dim`
supplies both. -/

qparmspec_def seqReq from "FormalRV/QParamSpec/Corpus/Small/91_PauliSeq.prog" for "program"

theorem seq_binders :
    seqReq.binders = [("v", some (.lit 2)), ("w", some (.lit 2))] := rfl

theorem seq_requires :
    seqReq.requires
      = SProp'.and (.cmp .lt (.lit 1) (.var "n")) (.cmp .le (.var "n") (.var "dim")) := rfl

theorem seq_assumes :
    seqReq.assumes
      = some ⟨.w ((Writer.ketE (SExpr.var "v") (Band.one Space.q (SExpr.lit 0))).tensor
                  (Writer.ketE (SExpr.var "w") (Band.one Space.q (SExpr.lit 1)))), none⟩ := rfl

theorem seq_ensures :
    seqReq.ensures
      = some ⟨.w ((Writer.ketE ((SExpr.lit 1).xor (SExpr.var "v"))
                      (Band.one Space.q (SExpr.lit 0))).tensor
                  (Writer.ketE ((SExpr.lit 1).xor (SExpr.var "w"))
                      (Band.one Space.q (SExpr.lit 1)))), none⟩ := rfl

-- ⚠ THE DEFAULT HEARTBEAT BUDGET IS NOT ENOUGH: this proof carries TWO gate actions and a
--   two-factor writer, so the `basisOf` simp calls are roughly double `pauli_correct`'s.
set_option maxHeartbeats 1000000 in
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
/-- ★★★★★ **`91_PauliSeq`'s PROGRAM SATISFIES ITS FILE'S SPEC** — two `X`s, two wires, one `useq`. -/
theorem seq_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (h1 : 1 < dim) :
    specTriple seqReq de fuel c dim
      (Com.useq (Com.embedU (BaseUCom.X 0)) (Com.embedU (BaseUCom.X 1))) := by
  have h0 : 0 < dim := by omega
  have hx : ∀ x : Nat, (Nat.xor 1 x).testBit 0 = !x.testBit 0 := by
    intro x
    rw [show Nat.xor 1 x = 1 ^^^ x from rfl, Nat.testBit_xor]
    simp
  have rt : ∀ n : Nat, toN ((n : ℂ)) = n := by intro n; simp [toN, toI]
  unfold specTriple
  rw [seq_binders]
  intro jv hjv jw hjw
  show (match seqReq.assumes, seqReq.ensures with
        | some pre, some post => _
        | _, _ => False)
  rw [seq_assumes, seq_ensures]
  simp only [Assertion.asWriter, underBinders, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ (by rfl)]
  set cc := (c.withVar "v" (jv : ℂ)).withVar "w" (jw : ℂ) with hcc
  set g := basisOf de fuel cc
      ((Writer.ketE (SExpr.var "v") (Band.one Space.q (SExpr.lit 0))).tensor
        (Writer.ketE (SExpr.var "w") (Band.one Space.q (SExpr.lit 1)))) (fun _ => false) with hg
  -- ★ THE TWO GATE ACTIONS, IN ORDER.  `c_eval (useq a b) = c_eval b ∘ c_eval a`.
  have hact0 : uc_eval (BaseUCom.X 0 : BaseUCom dim) * f_to_vec dim g
      = f_to_vec dim (update g 0 (!g 0)) := by
    rw [← Gate.toUCom_X dim 0]; exact gate_x_acts_on_basis dim 0 h0 g
  set g1 := update g 0 (!g 0) with hg1
  have hact1 : uc_eval (BaseUCom.X 1 : BaseUCom dim) * f_to_vec dim g1
      = f_to_vec dim (update g1 1 (!g1 1)) := by
    rw [← Gate.toUCom_X dim 1]; exact gate_x_acts_on_basis dim 1 h1 g1
  show satisfiesWriter de fuel cc dim _
    (c_eval (Com.embedU (BaseUCom.X 1)) (c_eval (Com.embedU (BaseUCom.X 0)) _))
  rw [c_eval_embedU_pure, hact0, c_eval_embedU_pure, hact1]
  set G := update g1 1 (!g1 1) with hG
  -- the two input wire values, read off the assignment the tensor writer builds
  have hgv : g 0 = Nat.testBit (toN (SExpr.evalF de fuel cc (SExpr.var "v"))) 0
           ∧ g 1 = Nat.testBit (toN (SExpr.evalF de fuel cc (SExpr.var "w"))) 0 := by
    constructor <;>
      simp [hg, basisOf, writeBits, Band.wires, toN, toI, SExpr.evalF, List.zipIdx, setAt]
  obtain ⟨hgu, hgw⟩ := hgv
  have e0 : G 0
      = Nat.testBit (toN (SExpr.evalF de fuel cc ((SExpr.lit 1).xor (SExpr.var "v")))) 0 := by
    have : G 0 = !(g 0) := by simp [hG, hg1, update]
    rw [this, hgu]; simp only [SExpr.evalF, rt]; exact (hx _).symm
  have e1 : G 1
      = Nat.testBit (toN (SExpr.evalF de fuel cc ((SExpr.lit 1).xor (SExpr.var "w")))) 0 := by
    have : G 1 = !(g 1) := by simp [hG, hg1, update]
    rw [this, hgw]; simp only [SExpr.evalF, rt]; exact (hx _).symm
  refine satisfiesWriter_of_support _ _ _ _ _ _ (outer_conjTranspose _) ?_
  show Writer.proj de fuel cc dim _ * _ = _
  rw [writer_tensor_is_mul, writer_ketE_is_padBand, writer_ketE_is_padBand]
  have hw0 : Band.wires de fuel cc (Band.one Space.q (SExpr.lit 0)) = [0] := by
    simp [Band.wires, toN, toI, SExpr.evalF]
  have hw1 : Band.wires de fuel cc (Band.one Space.q (SExpr.lit 1)) = [1] := by
    simp [Band.wires, toN, toI, SExpr.evalF]
  rw [hw0, hw1]
  simp only [padBand, List.zipIdx, List.foldl, one_mul]
  have p0 : BaseUCom.proj 0 dim (G 0) * f_to_vec dim G = f_to_vec dim G :=
    f_to_vec_proj_eq dim 0 h0 _ G rfl
  have p1 : BaseUCom.proj 1 dim (G 1) * f_to_vec dim G = f_to_vec dim G :=
    f_to_vec_proj_eq dim 1 h1 _ G rfl
  rw [← e0, ← e1]
  calc (BaseUCom.proj 0 dim (G 0) * BaseUCom.proj 1 dim (G 1))
          * (f_to_vec dim G * (f_to_vec dim G)ᴴ)
      = BaseUCom.proj 0 dim (G 0) * (BaseUCom.proj 1 dim (G 1) * f_to_vec dim G)
          * (f_to_vec dim G)ᴴ := by simp [Matrix.mul_assoc]
    _ = f_to_vec dim G * (f_to_vec dim G)ᴴ := by rw [p1, p0]

/-- ★ `91_PauliSeq` acts on wires 0 and 1, so it needs `1 < dim`; its `requires 1 < n ∧ n ≤ dim`
supplies it.  ⚠ TWO binders to instantiate here, not one. -/
theorem seq_pre_gives_dim_gt_one (de : DefEnv) (fuel : Nat) (dim : Nat) (e : List (String × ℂ))
    (h : seqReq.pre de fuel { vars := ("dim", ((dim : ℕ) : ℂ)) :: e }) : 1 < dim := by
  unfold SpecBlock.pre at h
  rw [seq_binders] at h
  have h0 := h 0 (by simp [toN, toI, SExpr.evalF]) 0 (by simp [toN, toI, SExpr.evalF])
  simp only [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar] at h0
  obtain ⟨hn, hnd⟩ := h0
  simp [SProp'.holds, SExpr.evalF, Ctx.lookupVar, toI] at hn hnd
  omega

/-! ## §5b ★★★★★ RUNG 3 — `92_PauliLoop`, **A PARAMETRIC LOOP**

★ THE FIRST ROW THAT IS NOT A FIXED CIRCUIT: one theorem for every `n` at once, at a SYMBOLIC trip
count.  It goes through `CorpusRail` §9d's driver, so the binder/band/matrix plumbing is absorbed
and what is left IS the content — the band width, the `ensures` value, and the loop's basis action.

⚠⚠ **THE `ensures` HAD TO BE `v ⊕ (2^n - 1)`, AND THAT IS FORCED, NOT COSMETIC.**  The driver's
`hrun` is `∀ j` **UNBOUNDED** (it has `j < bd` in scope and discards it), so the `ensures` value
must be correct at EVERY `j`, not only below the binder's bound:
* `xorN(n, v, 2^n-1)` — a RECURSIVE define, so true only for `n < fuel`;
* `2^n - 1 - v` — Nat subtraction, so `0` at `j ≥ 2^n` while the X-chain gives the complement of
  `j`'s low bits.  **Unprovable**, not merely awkward;
* `v ⊕ (2^n - 1)` — flips the low `n` bits and leaves the rest, which is EXACTLY what the circuit
  does, at every `j`.  It is also what the primer already writes for a `CNOT`. -/

qparmspec_def loopReq from "FormalRV/QParamSpec/Corpus/Small/92_PauliLoop.prog" for "program"

theorem loop_binders : loopReq.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl

theorem loop_assumes :
    loopReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none⟩ := rfl

theorem loop_ensures :
    loopReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor ((SExpr.lit 2).pow (.var "n") |>.sub (.lit 1)))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none⟩ := rfl

/-- ★ **THE FOLD LEAVES A WIRE AT OR ABOVE `N` ALONE** — trip `k` touches only wire `k`. -/
theorem flip_fold_apply_ge : ∀ (N : Nat) (f : BasisFn) (w : Nat), N ≤ w →
    ((List.range N).foldl (fun g k => update g k (!g k)) f) w = f w := by
  intro N
  induction N with
  | zero => intro f w _; rfl
  | succ M ih =>
      intro f w hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [update, if_neg (by omega : ¬ (w = M))]
      exact ih f w (by omega)

/-- ★★ **AND IT FLIPS EVERY WIRE BELOW `N`, EXACTLY ONCE.**  ⚠ The `w = M` case is where
`flip_fold_apply_ge` is needed: the last trip flips the value the FIRST `M` trips left there, and
they left it untouched precisely because `M ≤ M`. -/
theorem flip_fold_apply_lt : ∀ (N : Nat) (f : BasisFn) (w : Nat), w < N →
    ((List.range N).foldl (fun g k => update g k (!g k)) f) w = !(f w) := by
  intro N
  induction N with
  | zero => intro _ w hw; omega
  | succ M ih =>
      intro f w hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hwM : w = M
      · subst hwM
        -- ⚠ `subst` renames `M` to `w`; the last trip flips what the first `w` trips left, and
        --   they left it alone by `flip_fold_apply_ge` at `w ≤ w`.
        simp [update, flip_fold_apply_ge w f w (le_refl w)]
      · simp only [update, if_neg hwM]
        exact ih f w (by omega)

/-- ★★ **BIT `w` OF `j ⊕ (2^N - 1)` IS THE FLIP OF BIT `w` OF `j`, BELOW `N`.**  The whole
arithmetic content of the row. -/
theorem testBit_xor_mask (N j w : Nat) (hw : w < N) :
    Nat.testBit (j ^^^ (2 ^ N - 1)) w = !(Nat.testBit j w) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  cases Nat.testBit j w <;> rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
/-- ★★★★★★ **`92_PauliLoop`'s PROGRAM SATISFIES ITS FILE'S SPEC, AT A SYMBOLIC TRIP COUNT.**

⚠ Stated over the `Com`-LEVEL FOLD, exactly as `CorpusMeasAdder.finalCxCascade_correct` is: that is
the form `Circ.toBaseCom`'s `forRange` arm produces, and `Rail.toBaseCom_unrollAsc` is what connects
the two when a caller needs the `Circ` side. -/
-- ⚠ `de` IS EXPLICIT.  It was written `loopDefs` and `autoImplicit` silently bound it as a
--   VARIABLE — the theorem was true (and stronger: the `ensures` cites no `define`, so no `DefEnv`
--   can change it) but the name read as a real table that did not exist.
theorem loop_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim N : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hdim : N ≤ dim) :
    specTriple loopReq de F c dim
      ((List.range N).foldl
        (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X k))) Com.cskip) := by
  -- `n` is a PROGRAM parameter, not a spec binder: it survives `withVar "v"` untouched.
  have hvn : ∀ (j : Nat), SExpr.evalF de F (c.withVar "v" (j : ℂ)) (SExpr.var "n")
      = ((N : Nat) : ℂ) :=
    fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  refine specTriple_of_range_row _ _ _ _ _ _ "v" _ _ _ N (fun j => j ^^^ (2 ^ N - 1))
    loop_binders loop_assumes loop_ensures (fun j => hvn j) (fun j => ?_) hdim (fun j => ?_)
  · -- the `ensures` VALUE: `v ⊕ (2^n - 1)` at `v := j`
    refine valN_xor _ _ _ _ _ j (2 ^ N - 1)
      (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])) ?_
    exact valN_sub _ _ _ _ _ (2 ^ N) 1
      (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) (hvn j)) (valN_lit _ _ _ _)
      (Nat.one_le_two_pow)
  · -- the CHANNEL: each trip flips its own wire; the fold flips every wire below `N`
    have hloop := c_eval_loop_basis (dim := dim)
      (fun k => Com.embedU (BaseUCom.X k))
      (fun k g => update g k (!g k))
      (List.range N)
      (fun k hk g => c_eval_x_basis dim k (by have := List.mem_range.mp hk; omega) g)
      (writeBits (List.range N) j (fun _ => false))
    refine hloop.trans (congrArg (pureOf dim) ?_)
    -- both sides agree wire by wire
    funext w
    by_cases hw : w < N
    · rw [flip_fold_apply_lt N _ w hw, writeBits_range, writeBits_range, if_pos hw, if_pos hw,
          testBit_xor_mask N j w hw]
    · rw [flip_fold_apply_ge N _ w (by omega), writeBits_range, writeBits_range,
          if_neg hw, if_neg hw]

/-! ## §6 ⚠⚠⚠ THE SATISFIABILITY COMPANIONS — **AN UNSATISFIABLE HYPOTHESIS PASSES EVERY GATE**

`pauli_correct` and `seq_correct` are both of the form *"…for every `dim` and every environment the
`requires` admits…"*.  If NO environment satisfied the `requires`, both would be vacuously true and
would look exactly as green as they do now.  This corpus has shipped that defect before, which is
why the rule is to ship `*_is_satisfiable` beside the obligation rather than to argue it.

★ Each exhibits a WITNESS: concrete `n`, concrete `dim`.  ⚠ `seqReq` needs `1 < n`, so `n = 2` —
`n = 1` would satisfy `pauliReq` and NOT `seqReq`, which is the point of using different witnesses
rather than one shared pair. -/

theorem pauli_pre_is_satisfiable (de : DefEnv) (fuel : Nat) :
    pauliReq.pre de fuel
      { vars := ("dim", ((1 : ℕ) : ℂ)) :: [("n", ((1 : ℕ) : ℂ))] } := by
  unfold SpecBlock.pre
  rw [pauli_binders]
  intro jv hjv
  show SProp'.holds de fuel _ pauliReq.requires
  rw [pauli_requires]
  simp [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toI, toN]

theorem seq_pre_is_satisfiable (de : DefEnv) (fuel : Nat) :
    seqReq.pre de fuel
      { vars := ("dim", ((2 : ℕ) : ℂ)) :: [("n", ((2 : ℕ) : ℂ))] } := by
  unfold SpecBlock.pre
  rw [seq_binders]
  intro jv hjv jw hjw
  show SProp'.holds de fuel _ seqReq.requires
  rw [seq_requires]
  simp [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toI, toN]

/-! ## §7 ⚠⚠⚠ **A DEFECT IN `92_PauliLoop` / `93_PauliCond` AS I WROTE THEM — RECORDED, NOT FIXED**

Their `ensures` cites `xorN`, a **RECURSIVE `define`**.  `SExpr.evalF`'s `.app` arm is the only
fuel-consuming one and a recursive define burns a unit per step, so `xorN(n, …)` needs `fuel > n`:
past the fuel the recursion bottoms out at `0` and the clause silently reads `= 0`.

⇒ **THOSE TWO SPECS ARE TRUE ONLY FOR `n < fuel`**, and every consumer passes `fuel := 64`.  That is
a hidden bound inside a numeral — exactly what this tree's own rule forbids.

★ THE FIX IS A FUEL-FREE SPELLING, and `Σ` consumes NO fuel:
* `92_PauliLoop` — the complement of an `n`-bit `v` is plain arithmetic: `2^n - 1 - v`.  No define
  at all.
* `93_PauliCond` — `Σ i < n . 2^i * ((bit(v,i) + bit(cst,i)) % 2)`.

⚠ NOT APPLIED YET, AND DELIBERATELY.  Editing a `.prog` obliges re-emitting its `.qppm`, and the
emitter currently **segfaults** (exit 139) against the half-refactored `QParamPPM/File.lean` another
session left in the tree.  Changing the source without re-emitting would leave the artifact stale
against it — the precise hazard `EmitQppmExamples.lean`'s own docstring names.  So the two `.prog`
files are left alone and the defect is written down here instead. -/

/-! ## §8 ★★★★★★ RUNG 4 — `93_PauliCond`, THE COMPILE-TIME CONDITIONAL

⚠ §7's RECORDED DEFECT IS STALE FOR THIS RUNG, AND THE `rfl` PINS BELOW ARE THE EVIDENCE.  §7 says
`92_PauliLoop`/`93_PauliCond`'s `ensures` cite `xorN` — a recursive `define`, hence fuel-bounded —
and that the fuel-free respelling was "NOT APPLIED YET".  It HAS been applied: `92` now reads
`v ⊕ (2^n - 1)` and `93` reads `v ⊕ cst`, neither of which calls a define.  `cond_ensures` is `rfl`
against the current parse, so if the old spelling were still there this section would not compile.

★ This rung is `92_PauliLoop` with an `if` inside the loop body, and it is the general form of the
four pure-frame gadgets already in the corpus (`ccPrepareConstRead`, `prepConst`, `cPrepConst`):
load a CONSTANT into a register by flipping the wires whose bit is set.

⚠⚠ **THE `if` IS RESOLVED AT ELABORATION, NOT ON THE DEVICE.**  `Circ.ite`'s predicate is a `GPred`
over the environment, so a trip contributes an `X` or a `cskip` — the cell family is
`fun k => if Nat.testBit CST k then … else …` and BOTH arms are real.  ★ Proving only the `then`
arm would be sound exactly when `cst` has every bit set, i.e. at the one degenerate constant; the
case split below is what stops that, and it is why `condflip_lt`/`condflip_ge` each carry it.

★ THE ROW IS THE SAME DRIVER AS RUNG 3 — `CorpusRail.specTriple_of_range_row`, fed a different
cell action.  Nothing new was added to the rail for the conditional. -/

qparmspec_def condReq from "FormalRV/QParamSpec/Corpus/Small/93_PauliCond.prog" for "program"

theorem cond_binders : condReq.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl

theorem cond_requires :
    condReq.requires
      = SProp'.and (.cmp .lt (.lit 0) (.var "n"))
          (SProp'.and (.cmp .le (.var "n") (.var "dim"))
            (.cmp .lt (.var "cst") ((SExpr.lit 2).pow (.var "n")))) := rfl

theorem cond_assumes :
    condReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none⟩ := rfl

theorem cond_ensures :
    condReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor (SExpr.var "cst"))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none⟩ := rfl

/-- the per-trip basis action: flip wire `k` exactly when bit `k` of the constant is set. -/
abbrev condAct (CST : Nat) : Nat → BasisFn → BasisFn :=
  fun k g => if Nat.testBit CST k then update g k (!g k) else g

/-- ★ **A WIRE AT OR ABOVE `N` IS UNTOUCHED** — trip `k` names only wire `k`, in either arm. -/
theorem condflip_ge (CST : Nat) : ∀ (N : Nat) (f : BasisFn) (w : Nat), N ≤ w →
    ((List.range N).foldl (fun g k => condAct CST k g) f) w = f w := by
  intro N
  induction N with
  | zero => intro f w _; rfl
  | succ M ih =>
      intro f w hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [condAct]
      by_cases hb : Nat.testBit CST M
      · rw [if_pos hb]
        simp only [update, if_neg (by omega : ¬ (w = M))]
        exact ih f w (by omega)
      · rw [if_neg hb]
        exact ih f w (by omega)

/-- ★★ **AND A WIRE BELOW `N` IS XOR'd WITH ITS OWN CONSTANT BIT.**  ⚠ The `w = M` case needs
`condflip_ge` at `w ≤ w`: the last trip acts on what the first `w` trips left there, and they left
it alone precisely because they only name wires below `w`. -/
theorem condflip_lt (CST : Nat) : ∀ (N : Nat) (f : BasisFn) (w : Nat), w < N →
    ((List.range N).foldl (fun g k => condAct CST k g) f) w
      = xor (f w) (Nat.testBit CST w) := by
  intro N
  induction N with
  | zero => intro _ w hw; omega
  | succ M ih =>
      intro f w hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [condAct]
      by_cases hwM : w = M
      · subst hwM
        by_cases hb : Nat.testBit CST w
        · rw [if_pos hb]
          simp only [update]
          rw [condflip_ge CST w f w (le_refl w), hb]
          cases f w <;> rfl
        · rw [if_neg hb]
          rw [condflip_ge CST w f w (le_refl w)]
          simp [hb]
      · by_cases hb : Nat.testBit CST M
        · rw [if_pos hb]
          simp only [update, if_neg hwM]
          exact ih f w (by omega)
        · rw [if_neg hb]
          exact ih f w (by omega)

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
/-- ★★★★★★ **THE CONSTANT-LOAD ROW, PROVED ONCE — A CALLER CITES IT, IT DOES NOT RE-DERIVE IT.**

★★ THIS IS WHAT A GADGET SPEC IS FOR.  `93_PauliCond`'s program, `94_PauliCall`'s `loadConst`
gadget and `94`'s program are THREE BLOCKS ABOUT ONE SEMANTIC FACT: a band-load that flips exactly
the wires whose bit is set in a constant.  Proving each separately re-derives the adder every time
somebody calls one — precisely what a contract exists to avoid.

★ THE BLOCK IS A PARAMETER, and so are its three names: binder `xv`, width `wv`, constant `kv`.
A caller supplies its OWN names and its OWN two value facts and gets its own row.  That is a gadget
contract instantiated at a call site, in the only vocabulary this layer has — the block's
denotations.

⚠ THE CIRCUIT IS SHARED TOO, deliberately: `93`'s program IS `94`'s gadget body, so the fold is
literally the same `Com`.  Were it not, this would be the wrong abstraction and the rows would have
to differ. -/
theorem constLoad_row (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim W K : Nat)
    (xv wv kv : String)
    (hB : b.binders = [(xv, some ((SExpr.lit 2).pow (.var wv)))])
    (hA : b.assumes = some ⟨.w (.ketE (.var xv) (.range .q (.lit 0) (.var wv))), none⟩)
    (hE : b.ensures
        = some ⟨.w (.ketE ((SExpr.var xv).xor (.var kv)) (.range .q (.lit 0) (.var wv))), none⟩)
    (hWv : ∀ j : Nat, SExpr.evalF de F (c.withVar xv (j : ℂ)) (SExpr.var wv) = ((W : Nat) : ℂ))
    (hKv : ∀ j : Nat, SExpr.evalF de F (c.withVar xv (j : ℂ)) (SExpr.var kv) = ((K : Nat) : ℂ))
    (hdim : W ≤ dim) :
    specTriple b de F c dim
      ((List.range W).foldl (fun acc i => Com.useq acc
        (if Nat.testBit K i then Com.embedU (BaseUCom.X i) else Com.cskip)) Com.cskip) := by
  have hxv : ∀ j : Nat, SExpr.evalF de F (c.withVar xv (j : ℂ)) (SExpr.var xv) = ((j : Nat) : ℂ) :=
    fun j => valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  refine specTriple_of_range_row _ _ _ _ _ _ xv _ _ _ W (fun j => Nat.xor j K)
    hB hA hE (fun j => hWv j) (fun j => ?_) hdim (fun j => ?_)
  · exact valN_xor _ _ _ _ _ j K (hxv j) (hKv j)
  · have hloop := c_eval_loop_basis (dim := dim)
      (fun i => if Nat.testBit K i then Com.embedU (BaseUCom.X i) else Com.cskip)
      (condAct K) (List.range W)
      (fun i hi g => by
        have hid : i < dim := by have := List.mem_range.mp hi; omega
        by_cases hb : Nat.testBit K i
        · simp only [if_pos hb, condAct]; exact c_eval_x_basis dim i hid g
        · simp only [if_neg hb, condAct]; exact c_eval_cskip_pure g)
      (writeBits (List.range W) j (fun _ => false))
    refine hloop.trans (congrArg (pureOf dim) ?_)
    funext w
    by_cases hw : w < W
    -- ⚠ the `ensures` value arrives as a BETA-REDEX `((fun j => j.xor K) j)`, so `rw` cannot match
    --   `Nat.testBit_xor` against it; `simp` beta-reduces first.
    · rw [condflip_lt K W _ w hw, writeBits_range, writeBits_range, if_pos hw, if_pos hw]
      exact (Nat.testBit_xor j K w).symm
    · rw [condflip_ge K W _ w (by omega), writeBits_range, writeBits_range, if_neg hw, if_neg hw]

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
/-- ★★★★★★ **`93_PauliCond`'s PROGRAM SATISFIES ITS FILE'S SPEC**, at a symbolic trip count AND a
symbolic constant — so neither the loop bound nor the conditional is instantiated away.

⚠ Stated over the `Com`-level fold, the form `Circ.toBaseCom`'s `forRange` arm produces; that is
rung 3's convention and `Rail.toBaseCom_unrollAsc` is what connects it to the `Circ` side.
⚠ The `DefEnv` is an EXPLICIT parameter here.  `loop_correct` one rung down takes `loopDefs`, which
is nowhere defined in this file — it is an AUTO-BOUND IMPLICIT, so that row is silently stated over
an arbitrary environment.  Sound, because rung 3's `ensures` calls no `define`; but it is an
accident rather than a decision, and this row does not repeat it. -/
theorem cond_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim N CST : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hCc : c.lookupVar "cst" = (CST : ℂ))
    (hdim : N ≤ dim) :
    specTriple condReq de F c dim
      ((List.range N).foldl
        (fun acc k => Com.useq acc
          (if Nat.testBit CST k then Com.embedU (BaseUCom.X k) else Com.cskip)) Com.cskip) :=
  -- ★ CITES THE CONTRACT.  Nothing about what a constant-load MEANS is re-derived here;
  --   only this block's own two value facts are supplied.
  constLoad_row _ de F c dim N CST "v" "n" "cst"
    cond_binders cond_assumes cond_ensures
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc))
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hCc)) hdim
/-- ⚠⚠ **ANTI-VACUITY — a witness where BOTH arms of the conditional fire.**  `cst = 2` at `n = 2`
has bit 0 CLEAR and bit 1 SET, so the `else` arm is exercised at trip 0 and the `then` arm at trip
1.  A witness at `cst = 3` would take the `then` arm twice and prove nothing about the `else`. -/
theorem cond_pre_is_satisfiable (de : DefEnv) (fuel : Nat) :
    condReq.pre de fuel
      { vars := ("dim", ((2 : ℕ) : ℂ)) :: [("n", ((2 : ℕ) : ℂ)), ("cst", ((2 : ℕ) : ℂ))] } := by
  unfold SpecBlock.pre
  rw [cond_binders]
  intro jv hjv
  show SProp'.holds de fuel _ condReq.requires
  rw [cond_requires]
  -- ⚠ THE THIRD CONJUNCT `cst < 2^n` NEEDS A `norm_num` CHASER.  `simp` reduces it to
  --   `2 < ⌊(2^2).re⌋` — a ℂ-valued power projected back to ℤ — which it will not evaluate.
  --   `pauli`/`seq` never met this because their `requires` carries no `pow`.
  simp [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toI, toN]
  norm_num

#print axioms cond_correct

/-! ## §9 ★★★★★★ RUNG 5 — `94_PauliCall`, A GADGET CALL.  BOTH ROWS.

★ This rung is rung 4's body moved behind a gadget boundary, so anything that changes is
attributable to the CALL and not to the content.  Both the GADGET (`loadConst`) and the PROGRAM
that calls it are proved, and they are the same circuit — which is the honest statement of what a
call costs at this layer: nothing.

⚠⚠ **`94` IS NOW RESPELLED FUEL-FREE TOO, AND THAT CHANGED THESE TWO ROWS.**  An earlier draft
kept `xorN` — a RECURSIVE `define` — and carried the bound in the STATEMENT (`F + (W+1)`), which is
the repo's documented pattern and is sound.  But `ppmSpecSat` takes a FIXED `fuel`, so a row that
needs `fuel > w` cannot close the `.qppm` obligation at every `w`; it proves the `.prog` row and
stops there.
★ `v ⊕ k` is PRIMITIVE — no `.app`, hence no fuel at all — so the rows below are stated at a bare
`F` and the obligation closes at every parameter point.  The `xorN` route was not wrong; it was
the one that could not be finished.

★ THE CELL MACHINERY IS §8's, UNCHANGED.  `condAct`/`condflip_lt`/`condflip_ge` are reused
verbatim — the body is rung 4's, so a second copy would be the duplication this repo forbids. -/

qparmspec_defs callDefs from "FormalRV/QParamSpec/Corpus/Small/94_PauliCall.prog"
qparmspec_def loadConstReq from "FormalRV/QParamSpec/Corpus/Small/94_PauliCall.prog" for "loadConst"
qparmspec_def callProgReq from "FormalRV/QParamSpec/Corpus/Small/94_PauliCall.prog" for "program"

-- ⚠ `call_bit_lookup` / `call_xorN_lookup` DELETED: with the `⊕` spelling nothing resolves a
--   `define` any more, so both had zero consumers.  Deleted by consumer count, per the repo rule;
--   they are in git if the `xorN` route is ever revived.

/-! ### the GADGET row -/

theorem lc_binders : loadConstReq.binders = [("v", some ((SExpr.lit 2).pow (.var "w")))] := rfl

theorem lc_assumes :
    loadConstReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "w"))), none⟩ := rfl

theorem lc_ensures :
    loadConstReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor (SExpr.var "k"))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "w"))), none⟩ := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
theorem loadConst_correct (F : Nat) (c : Ctx) (dim W K : Nat)
    (hWc : c.lookupVar "w" = (W : ℂ)) (hKc : c.lookupVar "k" = (K : ℂ))
    (hdim : W ≤ dim) :
    specTriple loadConstReq callDefs F c dim
      ((List.range W).foldl
        (fun acc i => Com.useq acc
          (if Nat.testBit K i then Com.embedU (BaseUCom.X i) else Com.cskip)) Com.cskip) :=
  -- ★ CITES THE CONTRACT.  Nothing about what a constant-load MEANS is re-derived here;
  --   only this block's own two value facts are supplied.
  constLoad_row _ callDefs F c dim W K "v" "w" "k"
    lc_binders lc_assumes lc_ensures
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hWc))
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hKc)) hdim
/-! ### the PROGRAM row — same circuit, the file's own outer names -/

theorem cp_binders : callProgReq.binders = [("v", some ((SExpr.lit 2).pow (.var "n")))] := rfl

theorem cp_assumes :
    callProgReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none⟩ := rfl

theorem cp_ensures :
    callProgReq.ensures
      = some ⟨.w (.ketE ((SExpr.var "v").xor (SExpr.var "cst"))
                        (Band.range Space.q (SExpr.lit 0) (SExpr.var "n"))), none⟩ := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.BQAlgo Matrix in
theorem callProg_correct (F : Nat) (c : Ctx) (dim N CST : Nat)
    (hNc : c.lookupVar "n" = (N : ℂ)) (hCc : c.lookupVar "cst" = (CST : ℂ))
    (hdim : N ≤ dim) :
    specTriple callProgReq callDefs F c dim
      ((List.range N).foldl
        (fun acc i => Com.useq acc
          (if Nat.testBit CST i then Com.embedU (BaseUCom.X i) else Com.cskip)) Com.cskip) :=
  -- ★ CITES THE CONTRACT.  Nothing about what a constant-load MEANS is re-derived here;
  --   only this block's own two value facts are supplied.
  constLoad_row _ callDefs F c dim N CST "v" "n" "cst"
    cp_binders cp_assumes cp_ensures
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hNc))
    (fun j => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hCc)) hdim

theorem cp_requires :
    callProgReq.requires
      = SProp'.and (.cmp .lt (.lit 0) (.var "n"))
          (SProp'.and (.cmp .le (.var "n") (.var "dim"))
            (.cmp .lt (.var "cst") ((SExpr.lit 2).pow (.var "n")))) := rfl

/-- ⚠⚠ **ANTI-VACUITY FOR RUNG 5 — and it must be witnessed at the CALLER's names.**  The same
`n = 2, cst = 2` point as rung 4 (bit 0 clear, bit 1 set, so BOTH arms of the callee's conditional
fire).  Without this, `call_qppm_spec_holds` could be green on an unsatisfiable `requires` and say
nothing — exactly the pattern `unsatisfiable-hypothesis-passes-every-gate` records. -/
theorem callProg_pre_is_satisfiable (de : DefEnv) (fuel : Nat) :
    callProgReq.pre de fuel
      { vars := ("dim", ((2 : ℕ) : ℂ)) :: [("n", ((2 : ℕ) : ℂ)), ("cst", ((2 : ℕ) : ℂ))] } := by
  unfold SpecBlock.pre
  rw [cp_binders]
  intro jv hjv
  show SProp'.holds de fuel _ callProgReq.requires
  rw [cp_requires]
  simp [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toI, toN]
  norm_num

#print axioms callProg_pre_is_satisfiable

#print axioms loadConst_correct
#print axioms callProg_correct

end FormalRV.QParamSpec.Corpus.Small
