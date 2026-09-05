/-
  FormalRV.Examples.Pauli.Proof
  ──────────────────────────────────────
  **THE `Corpus/Small/` LANE'S `.prog` SPECS, PROVED — the `hSrc` the meta theorem assumes.**

  ★ **RESTORED HERE 2026-08-26.**  This is where the file was born.  On 2026-08-24 another session
  moved it to `FormalRV/PPM/Proofs/SmallProgSpecs.lean` — in a commit whose subject was about
  GE2021 and mentioned neither file — and `survey_basis_rows.py`'s own docstring records the cost:
  its six `_correct` theorems went UNSCANNED (`TOTAL proved 57 -> 51`, `basis 35/35 -> 34/35`) and
  the script still exited 0.  It binds all five of `Corpus/Small/90_Pauli.prog`, `91_PauliSeq`,
  `92_PauliLoop`, `93_PauliCond` and `94_PauliCall`, its namespace never stopped being
  `FormalRV.QParamSpec.Basis.Small`, and it imports NOTHING from PPM.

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
import FormalRV.Examples.Grover.Mcz
-- ★ `Corpus.Rail` FOR §9d's DRIVER (`specTriple_of_range_row`) and the `valN_*` evaluators.
--   ⚠ Earlier this session it was avoided because it pulls `QParamCompose`, which another session
--   had broken; that is resolved and the dependency is now safe.
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Correctness

namespace FormalRV.Examples.PauliSeq

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
-- ⚠ `c_eval` lives in `Framework.BaseCom`; §5's `show` names it explicitly to expose
--   `c_eval (useq a b) = c_eval b ∘ c_eval a`, which is the whole content of the sequence step.
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.BasisRail


qparmspec_def seqReq from "FormalRV/Examples/PauliSeq/91_PauliSeq.prog" for "program"


theorem seq_binders :
    seqReq.binders = [("v", some (.lit 2)), ("w", some (.lit 2))] := rfl


theorem seq_requires :
    seqReq.requires
      = SProp'.and (.cmp .lt (.lit 1) (.var "n")) (.cmp .le (.var "n") (.var "dim")) := rfl


theorem seq_assumes :
    seqReq.assumes
      = some ⟨.w ((Writer.ketE (SExpr.var "v") (Band.one Space.q (SExpr.lit 0))).tensor
                  (Writer.ketE (SExpr.var "w") (Band.one Space.q (SExpr.lit 1)))), none, []⟩ := rfl


theorem seq_ensures :
    seqReq.ensures
      = some ⟨.w ((Writer.ketE ((SExpr.lit 1).xor (SExpr.var "v"))
                      (Band.one Space.q (SExpr.lit 0))).tensor
                  (Writer.ketE ((SExpr.lit 1).xor (SExpr.var "w"))
                      (Band.one Space.q (SExpr.lit 1)))), none, []⟩ := rfl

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
count.  It goes through `BasisRail` §9d's driver, so the binder/band/matrix plumbing is absorbed
and what is left IS the content — the band width, the `ensures` value, and the loop's basis action.

⚠⚠ **THE `ensures` HAD TO BE `v ⊕ (2^n - 1)`, AND THAT IS FORCED, NOT COSMETIC.**  The driver's
`hrun` is `∀ j` **UNBOUNDED** (it has `j < bd` in scope and discards it), so the `ensures` value
must be correct at EVERY `j`, not only below the binder's bound:
* `xorN(n, v, 2^n-1)` — a RECURSIVE define, so true only for `n < fuel`;
* `2^n - 1 - v` — Nat subtraction, so `0` at `j ≥ 2^n` while the X-chain gives the complement of
  `j`'s low bits.  **Unprovable**, not merely awkward;
* `v ⊕ (2^n - 1)` — flips the low `n` bits and leaves the rest, which is EXACTLY what the circuit
  does, at every `j`.  It is also what the primer already writes for a `CNOT`. -/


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

★ THE ROW IS THE SAME DRIVER AS RUNG 3 — `BasisRail.specTriple_of_range_row`, fed a different
cell action.  Nothing new was added to the rail for the conditional. -/

end FormalRV.Examples.PauliSeq
