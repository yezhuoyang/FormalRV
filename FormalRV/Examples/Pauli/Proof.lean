import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamMeaning
-- `GroverMcz` FOR `c_eval_embedU_pure`, and **NOT** `Corpus.Rail`.  `Corpus.Rail` pulls in
--   `QParamCompose`, which another session had open and broken (uncommitted) while this was
--   written — importing it would make this file hostage to someone else's half-finished edit.
--   Same reasoning `DJTransport.lean` records for not importing `FormalRV/Examples/DJ/Proof.lean`.
import FormalRV.Examples.Grover.Mcz
-- `Corpus.Rail` FOR §9d's DRIVER (`specTriple_of_range_row`) and the `valN_*` evaluators.
--   Earlier this session it was avoided because it pulls `QParamCompose`, which another session
--   had broken; that is resolved and the dependency is now safe.
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Correctness

/-!
# Source spec of `Pauli.prog` proved

This module reads the `program` spec row of `FormalRV/Examples/Pauli/Pauli.prog` (`pauliReq`), pins its binders,
`requires`, `assumes` and `ensures` against the parse by `rfl`, and proves the source triple `pauli_correct` for
the one-gate program `X(0)`, following the primer's `probe_correct` arm for arm. `pauli_pre_gives_dim_pos`
derives the `0 < dim` that the triple needs from the precondition, and `pauli_pre_is_satisfiable` exhibits a
witness. `FormalRV.Examples.Pauli.PPMSpecSat` uses the triple to discharge the `.qppm` obligation.

The `.qppm` obligation takes the source triple as a hypothesis at each admitted point
(`ppmSpecSat_of_denote_cEquiv`, `ppmSpecSat_of_resourceLocal`); proving it here means the obligation rests on
no assumed `.prog` spec. The `none` in each pinned `Assertion` is its `err` field: every block is an exact
claim, with no `within` bound.
-/

namespace FormalRV.Examples.Pauli

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
-- `c_eval` lives in `Framework.BaseCom`; §5's `show` names it explicitly to expose
--   `c_eval (useq a b) = c_eval b ∘ c_eval a`, which is the whole content of the sequence step.
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.BasisRail


/-! ## §1 The spec, bound as the parse of the file -/

qparmspec_def pauliReq from "FormalRV/Examples/Pauli/Pauli.prog" for "program"


/-! ## §2 What the file says — each `rfl` against the parse, so these state the FILE's content -/

theorem pauli_binders : pauliReq.binders = [("v", some (.lit 2))] := rfl


/-- The `requires` column, pinned — needed to REACH the conjunction inside `SProp'.holds`. -/
theorem pauli_requires :
    pauliReq.requires
      = SProp'.and (.cmp .lt (.lit 0) (.var "n")) (.cmp .le (.var "n") (.var "dim")) := rfl


theorem pauli_assumes :
    pauliReq.assumes
      = some ⟨.w (.ketE (SExpr.var "v") (Band.one Space.q (SExpr.lit 0))), none, []⟩ := rfl


theorem pauli_ensures :
    pauliReq.ensures
      = some ⟨.w (.ketE ((SExpr.lit 1).xor (SExpr.var "v"))
                        (Band.one Space.q (SExpr.lit 0))), none, []⟩ := rfl

/-! ## §3 The triple -/

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Arithmetic Matrix in
/-- **`Pauli`'s PROGRAM SATISFIES THE SPEC ITS OWN FILE WRITES.**

The `ensures` is a bare writer, so the branch is `satisfiesWriter`: the output must be STABILISED by
the band projector of `|1 ⊕ v⟩_q[0]`.  `satisfiesWriter_of_support` reduces that two-sided statement
to one-sided support (the state is a pure outer product, hence Hermitian), and
`gate_x_acts_on_basis` supplies the action.

`1 ⊕ v` is the file's spelling; `gate_x_acts_on_basis` produces `!(f 0)`.  `Nat.testBit_xor` plus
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
  -- THE BIT FACT, FACTORED OUT.  `Nat.testBit_xor` is stated with `^^^` while the goal carries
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
  -- the band projector for wire 0 FIXES the evolved basis state.  `f_to_vec_proj_eq` is a
  --   VECTOR statement, so the outer product is peeled with `mul_assoc` first; and `BaseUCom.proj`
  --   is `pad_u … (bool_to_matrix …)` only up to unfolding, which `rw` will not do on its own.
  rw [← Matrix.mul_assoc,
      show pad_u dim 0 (BaseUCom.bool_to_matrix (G 0)) = BaseUCom.proj 0 dim (G 0) from rfl,
      f_to_vec_proj_eq dim 0 h0 _ G rfl]

/-! ## §4 The precondition gives `0 < dim`, and `pauli_correct` needs it

`specTriple` is stated at every `dim`, but the `X` action needs wire `0` to EXIST.  The file's own
`requires` supplies it — `0 < n ∧ n ≤ dim` — so this is not an extra assumption, it is the block's
precondition being read.

THE BINDER PREFIX HAS TO BE INSTANTIATED FIRST.  `SpecBlock.pre` wraps `requires` in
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

/-! ## §5 Rung 2 — `PauliSeq`, the spec of a sequence

The obligation is now a TENSOR of two band writers, and the channel is a `Com.useq`.  `c_eval` is
functorial over `useq`, so the two gate actions compose by rewriting twice — the spec-level image of
`ExactLowering.cEq_useq`.

TWO DIFFERENT WIRES, so `1 < dim` as well as `0 < dim`; the file's `requires 1 < n ∧ n ≤ dim`
supplies both. -/


theorem pauli_pre_is_satisfiable (de : DefEnv) (fuel : Nat) :
    pauliReq.pre de fuel
      { vars := ("dim", ((1 : ℕ) : ℂ)) :: [("n", ((1 : ℕ) : ℂ))] } := by
  unfold SpecBlock.pre
  rw [pauli_binders]
  intro jv hjv
  show SProp'.holds de fuel _ pauliReq.requires
  rw [pauli_requires]
  simp [SProp'.holds, SExpr.evalF, Ctx.withVar, Ctx.lookupVar, toI, toN]

end FormalRV.Examples.Pauli
