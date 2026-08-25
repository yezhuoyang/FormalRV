/-
  FormalRV.QParamSpec.Corpus.Small.Proof
  ──────────────────────────────────────
  **`90_Pauli`'s `.prog` SPEC, PROVED — the `hSrc` the meta theorem assumes.**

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
import FormalRV.Arithmetic.Correctness

namespace FormalRV.QParamSpec.Corpus.Small

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
-- ⚠ `c_eval` lives in `Framework.BaseCom`; §5's `show` names it explicitly to expose
--   `c_eval (useq a b) = c_eval b ∘ c_eval a`, which is the whole content of the sequence step.
open FormalRV.Framework.BaseCom (c_eval)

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
      = some ⟨.w (.ketE (SExpr.var "v") (Band.one Space.q (SExpr.lit 0)))⟩ := rfl

theorem pauli_ensures :
    pauliReq.ensures
      = some ⟨.w (.ketE ((SExpr.lit 1).xor (SExpr.var "v"))
                        (Band.one Space.q (SExpr.lit 0)))⟩ := rfl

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
                  (Writer.ketE (SExpr.var "w") (Band.one Space.q (SExpr.lit 1))))⟩ := rfl

theorem seq_ensures :
    seqReq.ensures
      = some ⟨.w ((Writer.ketE ((SExpr.lit 1).xor (SExpr.var "v"))
                      (Band.one Space.q (SExpr.lit 0))).tensor
                  (Writer.ketE ((SExpr.lit 1).xor (SExpr.var "w"))
                      (Band.one Space.q (SExpr.lit 1))))⟩ := rfl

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

end FormalRV.QParamSpec.Corpus.Small
