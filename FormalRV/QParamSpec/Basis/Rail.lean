/-
  FormalRV.QParamSpec.BasisRail — ★★★★★★ **THE ONE PROOF PATH, WRITTEN ONCE.**

  ⚠⚠ Owner directive (2026-08-22): *"keep consolidat[ing] the unique proof path: `Circ → elabAt →
  toBaseCom → c_eval`, also the unique way to bind the parsed program/spec with the proof. Make it
  as simple and elegant as possible."*  This file IS that path.  Nothing else may re-derive it —
  `one-canonical-proof-path-no-second-rail`.

  ★ THE PATH, IN FOUR STEPS, AND WHERE EACH ONE LIVES:

  | # | step                                   | what does it            | where               |
  |---|----------------------------------------|-------------------------|---------------------|
  | 1 | `.prog` text ⟶ `Circ` + `SpecBlock`   | `prog_env`/`qparmspec_*`| `QParamFromProg`    |
  | 2 | parametric `Circ` ⟶ ground `Circ`     | `elabAt genv aenv fuel` | `QParam.Elab`       |
  | 3 | ground `Circ` ⟶ `Option (BaseCom dim)`| `Circ.toBaseCom`        | `GateLangLower`     |
  | 4 | `BaseCom` ⟶ density semantics         | `c_eval`                | `Core/DensitySem`   |

  Steps 1–3 are pinned per gadget by `rfl` (`X_body`, `X_elab`, `X_lower`).  Step 4 is where the
  MATHEMATICS is, and everything mathematical about a BASIS-writer row funnels through exactly one
  theorem here: `c_eval_pure_of_basis_action`.

  ★★ WHY ONE RULE AND NOT ONE PER GATE.  Before this file, `deferMz` needed a CNOT lemma and `MAJ`
  would have needed a Toffoli lemma with the same six lines of proof.  The content is not the gate
  — it is that *a unitary with a known basis action relabels a pure basis outer product*.  Stated
  once over an arbitrary `BaseUCom`, every gate is a two-line corollary.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Arithmetic.Correctness
-- ⚠ for `decodeReg_eq_mod_of_testBit` / `decodeReg_succ_eq`, which `mod_two_pow_succ` below is
--   derived from rather than re-proved by hand against `Nat.testBit`.
import FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue
-- for `minusAt` / `cnot_minusAt`, the `|−⟩` calculus §14b joins `toVec` to.  ⚠ NOT a cycle:
-- nothing in `DJ.lean`'s closure imports `Corpus.*` (checked 2026-08-23).
import FormalRV.Examples.DJ.GadgetSpec
-- for `unrollAsc` / `elab_forRange`, which §10 lowers.
import FormalRV.QParam.Elab
-- for `comUnitary` / `c_eval_of_comUnitary` — §14's CASCADE arm.  ⚠ This module is the CANONICAL
-- re-export location; `SignedBasis` owns the constant and there is no second one.
import FormalRV.QParam.Unitary
-- for `uniformBand` / `bandAssign` / `bandMat_on_zeros_norm` — §14d's Σ arm.  ⚠ Its whole import
-- list (`QParam.Elab`, `GateLangLower`, `Core.DensitySem`) is already in this file's closure.
import FormalRV.QParam.Ex1_ParallelH
-- for `underBinders_mp1`, the ONLY existing way to reason under a block's `∀` prefix.
import FormalRV.QParamSpec.QParam.QParamCompose
-- ★ §8b′ ONLY: `Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits`, which IS Draper's `wn-eqn`
--   (`Σ_{i≥1} ⌊n/2ⁱ⌋ = n − w(n)`) at `p = 2`.  Checked BEFORE writing an induction: Mathlib has
--   the arithmetic, so §8b′ builds only the stationary-bound generalisation and the transport.
import Mathlib.Data.Nat.Digits.Lemmas

import FormalRV.QParamSpec.ExprLemmas
namespace FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix FormalRV.BQAlgo

/-! ## §1 ★★★★★★ THE RULE

Everything a basis-writer row needs from the density semantics. -/

/-- ★★★★★★ **A UNITARY WITH A KNOWN BASIS ACTION RELABELS A PURE BASIS OUTER PRODUCT.**

This is the whole of step 4 for a basis row.  `c_eval` of an `embedU` is `U ρ Uᴴ`; when `ρ` is
`|f⟩⟨f|` and `U|f⟩ = |f'⟩`, the result is `|f'⟩⟨f'|` — no superposition is ever created, so no
amplitude bookkeeping is needed anywhere downstream.

★ Every gate below is a corollary.  Adding a new gate to the rail means supplying its
`gate_*_acts_on_basis` and NOTHING else. -/
theorem c_eval_pure_of_basis_action {dim : Nat} (U : BaseUCom dim) (f f' : BasisFn)
    (h : uc_eval U * f_to_vec dim f = f_to_vec dim f') :
    c_eval (Com.embedU U) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim f' * (f_to_vec dim f')ᴴ := by
  rw [c_eval_embedU_pure, h]

/-! ## §2 THE GATES — each a two-line instance of §1

⚠ These are the ONLY place `Gate.toUCom_*` is unfolded on the corpus rail.  A row that reaches for
`gate_cx_acts_on_basis` directly is building a second rail. -/

/-- CNOT: XOR the control into the target. -/
theorem c_eval_cx_basis (dim c t : Nat) (hc : c < dim) (ht : t < dim) (hne : c ≠ t) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.CNOT c t)) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (update f t (xor (f t) (f c)))
          * (f_to_vec dim (update f t (xor (f t) (f c))))ᴴ :=
  c_eval_pure_of_basis_action _ _ _ (by
    rw [← Gate.toUCom_CX dim c t]; exact gate_cx_acts_on_basis dim c t hc ht hne f)

/-- Toffoli: XOR the AND of the two controls into the target. -/
theorem c_eval_ccx_basis (dim a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.CCX a b c)) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (update f c (xor (f c) (f a && f b)))
          * (f_to_vec dim (update f c (xor (f c) (f a && f b))))ᴴ :=
  c_eval_pure_of_basis_action _ _ _ (by
    rw [← Gate.toUCom_CCX dim a b c]
    exact gate_ccx_acts_on_basis dim a b c ha hb hc hab hac hbc f)

/-- X: flip the wire. -/
theorem c_eval_x_basis (dim n : Nat) (h : n < dim) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.X n)) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (update f n (!f n)) * (f_to_vec dim (update f n (!f n)))ᴴ :=
  c_eval_pure_of_basis_action _ _ _ (by
    rw [← Gate.toUCom_X dim n]; exact gate_x_acts_on_basis dim n h f)

/-! ## §3 ★★★ READING A `define` — the ONE way

⚠⚠ **A `define` THAT DOES NOT RESOLVE EVALUATES TO `0`, SILENTLY.**  `SExpr.evalF`'s `.app` arm
returns `0` both when the name is missing from the `DefEnv` and when the fuel runs out
(`QParamExpr.lean:443`), so a row proved against `de = []` would be proving a claim about the
constant `0` and would still be green.  `prog-defines-never-reach-lean` is that bug, already paid
for once.

★ THE RULE: a row that mentions a `define` must be stated with the **parsed** `DefEnv` — the
`qparmspec_defs` constant for its own file — and must unfold it through a `rfl` lookup pin.

★ THE RECIPE, which is the same for every `define` in the corpus (`bit`, `delta`, `popCountBelow`,
`maj3`, `hIter`, `djF`):

```
theorem NAME_lookup : DEFS.find? (fun p => p.1 == "NAME")
    = some ("NAME", { params := [...], body := ... }) := rfl     -- the kernel reduces this

theorem NAME_unfold (fuel : Nat) (c : Ctx) (args...) :
    SExpr.evalF DEFS (fuel+1) c (SExpr.app "NAME" [args...])
      = SExpr.evalF DEFS fuel { c with vars := (params.zip vals) ++ c.vars } BODY := by
  conv_lhs => rw [SExpr.evalF]      -- ⚠ `conv_lhs`: a bare `rw` matches the RHS first
  rw [NAME_lookup]
  rfl
```

⚠ Three traps, each paid for:
* `SExpr.evalF` is WELL-FOUNDED, so the unfold is NOT `rfl` — it needs the equation lemma.
* the `find?` IS `rfl`, but `simp` will NOT do it: `"bit" == "maj3"` is `Bool`-valued, not a
  `Decidable` proposition, so neither `decide` nor `simp +decide` reduces it.  The kernel does.
* `rw [SExpr.evalF]` rewrites the FIRST match, which is on the right-hand side.  Use `conv_lhs`.

★ And `.app` is the ONLY fuel-consuming arm, so a row with a `define` must carry its fuel as
`fuel + k` for `k` at least the call depth — `recursive-defines-are-fuel-bounded`. -/

/-! ## §4 ★★★★★★ THE DRIVER — a basis row is a BASIS-FUNCTION claim, nothing more

⚠ Before this section every row open-coded the SAME seven-line prologue (`unfold specTriple` /
`rw [X_binders]` / `intro` / `show (match …)` / `rw [X_assumes, X_ensures]` / `simp only [...]` /
`rw [toVec_of_isBasis …]`) and the SAME thirteen-line epilogue (`writer_*_is_padBand` rewrites,
`simp only [padBand, …]`, one `f_to_vec_proj_eq` per wire, a `calc` re-associating the projectors).
Measured across `probe`/`deferMz`/`qubitSwap`/`MAJ`: ~20 of ~45 lines per row were that boilerplate.

★ `specTriple_of_basis_relabel` absorbs all of it.  What a row must supply is ONE fact —
**the channel relabels the `assumes` assignment to some `act`, and `act` agrees with the `ensures`
cells** — and both halves are statements about `BasisFn`, i.e. pure computation.  No matrix algebra
reaches the row at all.

★ SCOPE, stated so it cannot become the next green-and-dead claim: this covers rows whose `assumes`
AND `ensures` are BASIS writers (`ketE`/`ketConst`/`tensor`).  Measured over the design corpus on
2026-08-22: **44 of the 63 unique blocks**.  It does NOT cover `|±⟩` (`isBasisWriter` is false),
phase (`.smul`), or Σ (`.sum`) rows — those land in `specTriple`'s state-EQUALITY arm and need
`toVec_smul` / `toVec_sum`, neither of which exists yet. -/

/-- the pure state an assignment names. -/
noncomputable def pureOf (dim : Nat) (f : BasisFn) : DensityMat dim :=
  f_to_vec dim f * (f_to_vec dim f)ᴴ

/-! ### ★ THE THREE GATE COROLLARIES AT THE `pureOf` SPELLING

⚠⚠ §1/§2 state `c_eval_x_basis` / `_cx_` / `_ccx_` at the UNFOLDED `f_to_vec dim f * (…)ᴴ`,
because `pureOf` is defined HERE and they come earlier in the file.  The two are DEFEQ but `rw`
matches SYNTACTICALLY, so every row that works at `pureOf` — which is every row, since §4's driver
and §5's loop rule both speak `pureOf` — has to cross the gap.  Crossing it once, here, is the
alternative to each lane keeping its own three-line restatement (two already had). -/

theorem c_eval_x_pure (dim n : Nat) (h : n < dim) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.X n)) (pureOf dim f) = pureOf dim (update f n (!f n)) :=
  c_eval_x_basis dim n h f

theorem c_eval_cx_pure (dim cw t : Nat) (hc : cw < dim) (ht : t < dim) (hne : cw ≠ t)
    (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.CNOT cw t)) (pureOf dim f)
      = pureOf dim (update f t (xor (f t) (f cw))) :=
  c_eval_cx_basis dim cw t hc ht hne f

theorem c_eval_ccx_pure (dim a b cw : Nat) (ha : a < dim) (hb : b < dim) (hc : cw < dim)
    (hab : a ≠ b) (hac : a ≠ cw) (hbc : b ≠ cw) (f : BasisFn) :
    c_eval (Com.embedU (BaseUCom.CCX a b cw)) (pureOf dim f)
      = pureOf dim (update f cw (xor (f cw) (f a && f b))) :=
  c_eval_ccx_basis dim a b cw ha hb hc hab hac hbc f

/-- the (wire, bit) CELLS a basis writer names. -/
noncomputable def writerCells (de : DefEnv) (fuel : Nat) (c : Ctx) :
    Writer → List (Nat × Bool)
  | .ketE e b       => (b.wires de fuel c).zipIdx.map
                         (fun p => (p.1, Nat.testBit (toN (SExpr.evalF de fuel c e)) p.2))
  | .ketConst bit b => (b.wires de fuel c).zipIdx.map (fun p => (p.1, bit))
  | .tensor l r     => writerCells de fuel c l ++ writerCells de fuel c r
  | .ketPlus _      => []
  | .ketMinus _     => []

/-- one cell fixes a pure basis state. -/
theorem pad_u_pureOf (dim q : Nat) (b : Bool) (f : BasisFn) (hq : q < dim) (hf : f q = b) :
    pad_u dim q (BaseUCom.bool_to_matrix b) * pureOf dim f = pureOf dim f := by
  have h1 : BaseUCom.proj q dim b * f_to_vec dim f = f_to_vec dim f :=
    f_to_vec_proj_eq dim q hq b f hf
  show pad_u dim q (BaseUCom.bool_to_matrix b) * (f_to_vec dim f * (f_to_vec dim f)ᴴ) = _
  rw [← Matrix.mul_assoc]
  show (BaseUCom.proj q dim b * f_to_vec dim f) * (f_to_vec dim f)ᴴ = _
  rw [h1]
  rfl

/-- ★★★★★★ a BASIS writer's projector SUPPORTS any assignment agreeing with its cells. -/
theorem writer_proj_support (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    ∀ (w : Writer), isBasisWriter w = true → ∀ (f : BasisFn),
      (∀ p ∈ writerCells de fuel c w, p.1 < dim ∧ f p.1 = p.2) →
      Writer.proj de fuel c dim w * pureOf dim f = pureOf dim f := by
  intro w
  induction w with
  | ketE e b =>
      intro _ f h
      simp only [Writer.proj, bandProj_eq_padBand]
      refine padBand_support dim _ _ _ ?_
      intro p hp
      have hc := h (p.1, Nat.testBit (toN (SExpr.evalF de fuel c e)) p.2)
        (by simp only [writerCells, List.mem_map]; exact ⟨p, hp, rfl⟩)
      exact pad_u_pureOf dim p.1 _ f hc.1 hc.2
  | ketConst bit b =>
      intro _ f h
      simp only [Writer.proj, bandProj_eq_padBand]
      refine padBand_support dim _ _ _ ?_
      intro p hp
      have hc := h (p.1, bit)
        (by simp only [writerCells, List.mem_map]; exact ⟨p, hp, rfl⟩)
      exact pad_u_pureOf dim p.1 _ f hc.1 hc.2
  | tensor l r ihl ihr =>
      intro hb f h
      simp only [isBasisWriter, Bool.and_eq_true] at hb
      simp only [Writer.proj]
      rw [Matrix.mul_assoc]
      rw [ihr hb.2 f (fun p hp => h p (by simp only [writerCells, List.mem_append]; exact Or.inr hp))]
      exact ihl hb.1 f (fun p hp => h p (by simp only [writerCells, List.mem_append]; exact Or.inl hp))
  | ketPlus b => intro hb _ _; simp [isBasisWriter] at hb
  | ketMinus b => intro hb _ _; simp [isBasisWriter] at hb

/-- ★★★★★★ **THE DRIVER.**  A row whose `assumes` and `ensures` are BASIS writers reduces to ONE
    claim about basis assignments: the channel relabels `assumes`' assignment to `act`, and `act`
    agrees with `ensures`' cells.  No matrix algebra survives into the row. -/
theorem specTriple_of_basis_relabel
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre post : Writer) (act : Ctx → BasisFn)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpre : isBasisWriter pre = true)
    (hpost : isBasisWriter post = true)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        (∀ p ∈ writerCells de fuel c' post, p.1 < dim ∧ (act c') p.1 = p.2)
        ∧ c_eval C (pureOf dim (basisOf de fuel c' pre (fun _ => false)))
            = pureOf dim (act c'))) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ hpre]
  show satisfiesWriter de fuel c' dim post (c_eval C (pureOf dim _))
  rw [hc'.2]
  exact satisfiesWriter_of_support _ _ _ _ _ _ (outer_conjTranspose _)
    (writer_proj_support de fuel c' dim post hpost (act c') hc'.1)

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `hrun`'s first conjunct is an AGREEMENT condition, and an
    `ensures` whose bands overlap with contradictory bits would make it UNSATISFIABLE — at which
    point the driver proves nothing and still goes green (`unsatisfiable-hypothesis-passes-every-gate`).
    This witness shows the condition IS inhabited. -/
theorem writerCells_agreement_is_satisfiable :
    ∀ p ∈ writerCells [] 0 default (Writer.ketConst false (Band.one Space.q (SExpr.lit 0))),
      p.1 < 1 ∧ (fun _ => false : BasisFn) p.1 = p.2 := by
  have hw : Band.wires [] 0 (default : Ctx) (Band.one Space.q (SExpr.lit 0)) = [0] := by
    simp [Band.wires, toN, toI, SExpr.evalF]
  intro p hp
  simp [writerCells, hw, List.zipIdx] at hp
  subst hp
  exact ⟨by omega, rfl⟩

/-- ★★★★★★ **TWO BANDS THAT DEMAND OPPOSITE BITS AT THE SAME WIRE MAKE THE PROJECTOR ZERO.**

`Writer.proj` of a `.tensor` is the PRODUCT of the two projectors, and each band's is a product of
per-wire `BaseUCom.proj`s — so a shared wire carrying opposite bits contributes
`proj w b * proj w (!b) = 0` and annihilates the whole thing. -/
theorem writer_proj_zero_of_wire_collision (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (bl br : Band) (b : Bool) (w : Nat)
    (hl : bl.wires de fuel c = [w]) (hr : br.wires de fuel c = [w]) :
    Writer.proj de fuel c dim (.tensor (.ketConst b bl) (.ketConst (!b) br)) = 0 := by
  show Writer.proj de fuel c dim (.ketConst b bl)
      * Writer.proj de fuel c dim (.ketConst (!b) br) = 0
  show bandProj dim (bl.wires de fuel c) (fun _ => b)
      * bandProj dim (br.wires de fuel c) (fun _ => !b) = 0
  rw [hl, hr]
  show (1 * BaseUCom.proj w dim b) * (1 * BaseUCom.proj w dim (!b)) = 0
  rw [Matrix.one_mul, Matrix.one_mul,
    BaseUCom.proj_mul_proj_ne w dim b (!b) (by cases b <;> simp)]

/-- ⚠⚠⚠ **AN OVERLAPPING `ensures` IS UNSATISFIABLE, NOT MERELY UNPROVABLE.**  With a zero
projector `satisfiesWriter` reads `0 = ρ`, so the ONLY state meeting such an `ensures` is the zero
matrix — which `c_eval` of a channel on a pure state never returns.

★ **THIS IS WHY A `requires` COLUMN MUST SEPARATE EVERY PAIR OF WIRES ITS WRITERS NAME**, and not
merely the pairs whose values happen to differ in the instance the author had in mind.  A band
separation stated one wire short does not weaken the row — it makes the row FALSE on the
configurations it lets through, while the block still parses and still reads as a contract. -/
theorem satisfiesWriter_wire_collision_forces_zero (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (bl br : Band) (b : Bool) (w : Nat)
    (hl : bl.wires de fuel c = [w]) (hr : br.wires de fuel c = [w])
    (ρ : DensityMat dim)
    (h : satisfiesWriter de fuel c dim (.tensor (.ketConst b bl) (.ketConst (!b) br)) ρ) :
    ρ = 0 := by
  have hz := writer_proj_zero_of_wire_collision de fuel c dim bl br b w hl hr
  have h' : Writer.proj de fuel c dim (.tensor (.ketConst b bl) (.ketConst (!b) br)) * ρ
      * (Writer.proj de fuel c dim (.tensor (.ketConst b bl) (.ketConst (!b) br)))ᴴ = ρ := h
  rw [hz] at h'
  simpa using h'.symm

/-! ## §5 ★★★★★★ THE LOOP RULE — a `for` is a FOLD, and it relabels

⚠ Every remaining chain row in the corpus (`majChain`, `umaChainRev`, `majChainInv`, `revRegSwap`,
`prepConst`, `finalCxCascade`, the Gidney cascades) is a `for` over a cell.  Without this they
would each carry their own induction; with it they carry an ARITHMETIC fold and nothing else.

★ The invariant travels with the ACCUMULATOR — at each step the circuit built so far carries the
initial assignment `f0` to the current `f`.  That is what makes the induction go through; the
naive form (invariant on the cell alone) does not, because the accumulator is not the identity
after the first trip.

★ `elab_forRange_peel` (`FormalRV/QParam/Elab.lean:413`) is the ELABORATION-side counterpart —
one more trip appends one more cell.  The two together are what a "for all widths" row needs.

⚠⚠ **THE CELL HYPOTHESIS IS BOUNDED, AND THAT IS NOT A CONVENIENCE.**  A parametric cell's WIRES
grow with the trip index — `finalCxCascade`'s trip `k` drives `CX(3*k, 3*k+1)` — so
`c_eval_cx_basis`'s `t < dim` is available only for the trips the loop actually makes.  Stated at
`∀ k` this rule would be unusable by every row it was written for: no `dim` bounds a cell at an
arbitrary `k`, and `c_eval` of an out-of-range `embedU` is not a relabelling.  The membership form
costs one `List.mem_range.mp` at the use site and nothing else. -/

/-- ★★★★★★ **THE LOOP RULE.**  If every cell the loop RUNS relabels a basis assignment, the whole
    loop relabels by the corresponding FOLD.  The invariant travels with the ACCUMULATOR, which is
    what makes the induction go through: at each step the circuit built so far carries `f0` to the
    current `f`. -/
theorem c_eval_foldl_basis {dim : Nat} (cell : Nat → BaseCom dim) (act : Nat → BasisFn → BasisFn) :
    ∀ (L : List Nat),
      (∀ k ∈ L, ∀ f, c_eval (cell k) (pureOf dim f) = pureOf dim (act k f)) →
      ∀ (C0 : BaseCom dim) (f0 f : BasisFn),
        c_eval C0 (pureOf dim f0) = pureOf dim f →
        c_eval (L.foldl (fun acc k => Com.useq acc (cell k)) C0) (pureOf dim f0)
          = pureOf dim (L.foldl (fun g k => act k g) f) := by
  intro L
  induction L with
  | nil => intro _ C0 f0 f h; exact h
  | cons k ks ih =>
      intro hcell C0 f0 f h
      refine ih (fun j hj => hcell j (List.mem_cons_of_mem _ hj))
        (Com.useq C0 (cell k)) f0 (act k f) ?_
      show c_eval (cell k) (c_eval C0 (pureOf dim f0)) = _
      rw [h, hcell k (by simp) f]

/-- the identity accumulator every loop starts from — `cskip` IS `fun ρ => ρ`. -/
theorem c_eval_cskip_pure {dim : Nat} (f : BasisFn) :
    c_eval (Com.cskip : BaseCom dim) (pureOf dim f) = pureOf dim f := rfl

/-- ★ the loop rule, specialised to the shape a lowered `for` actually has: a fold from `cskip`. -/
theorem c_eval_loop_basis {dim : Nat} (cell : Nat → BaseCom dim) (act : Nat → BasisFn → BasisFn)
    (L : List Nat)
    (hcell : ∀ k ∈ L, ∀ f, c_eval (cell k) (pureOf dim f) = pureOf dim (act k f))
    (f : BasisFn) :
    c_eval (L.foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) (pureOf dim f)
      = pureOf dim (L.foldl (fun g k => act k g) f) :=
  c_eval_foldl_basis cell act L hcell Com.cskip f f rfl

/-- ⚠⚠ **ANTI-VACUITY FOR THE BOUND.**  The bounded hypothesis would be pointless if it were only
    ever met at `∀ k` anyway.  This witness has a cell whose WIRE IS THE TRIP INDEX, so `k < dim`
    is exactly what membership supplies and the `∀ k` form could not have been used. -/
theorem c_eval_loop_basis_bound_is_satisfiable (dim : Nat) (h2 : 2 ≤ dim) (f : BasisFn) :
    c_eval ((List.range 2).foldl
              (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X k))) (Com.cskip : BaseCom dim))
            (pureOf dim f)
      = pureOf dim ((List.range 2).foldl (fun g k => update g k (!g k)) f) :=
  c_eval_loop_basis _ _ (List.range 2)
    (fun k hk g => c_eval_x_basis dim k (by have := List.mem_range.mp hk; omega) g) f

/-! ## §6 READING A VALUE OUT OF A BAND WRITE

⚠ Every row so far used SINGLE-wire bands (`.one`).  Every remaining row uses RANGES — `q[0, 3*n)`,
`q[base+2, base+2*bits+1 : 2)` — so `basisOf` becomes a `writeBits` over a list and a proof must be
able to READ a wire out of it.  Nothing in the tree could.

★ The agreement formulation avoids `Nodup` entirely: if every write to `w` agrees on `b`, the result
at `w` is `b`, whatever the order.  That is strictly weaker than requiring distinct wires and it is
what the corpus's strided bands actually satisfy. -/

/-- a wire NO write in the list touches keeps its old value. -/
theorem foldl_setAt_notMem :
    ∀ (ps : List (Nat × Bool)) (f : BasisFn) (w : Nat),
      (∀ q ∈ ps, q.1 ≠ w) →
      (ps.foldl (fun g p => setAt g p.1 p.2) f) w = f w := by
  intro ps
  induction ps with
  | nil => intro f w _; rfl
  | cons p ps ih =>
      intro f w h
      show (ps.foldl _ (setAt f p.1 p.2)) w = f w
      rw [ih (setAt f p.1 p.2) w (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      have hne : w ≠ p.1 := fun hh => (h p (by simp)) hh.symm
      simp [setAt, hne]

/-- ★ the SAME two facts for the FIXED-BIT fold over a bare wire list — the shape `basisOf`'s
`ketConst` arm actually produces (`(b.wires …).foldl (fun g w => setAt g w bit) f`), as opposed to
the `List (Nat × Bool)` fold `writeBits` produces.

⚠ `Corpus/MeasAdder/Proof.lean:5300` carries a LOCAL copy of the `notMem` half.  It predates this
one and should be deleted in favour of it; it is left alone here only because that file is another
lane's and a rename mid-session is how a `check_*` script silently stops running. -/
theorem foldl_setAtBit_notMem (bit : Bool) :
    ∀ (ws : List Nat) (f : BasisFn) (w : Nat), w ∉ ws →
      (ws.foldl (fun g x => setAt g x bit) f) w = f w := by
  intro ws
  induction ws with
  | nil => intro f w _; rfl
  | cons x xs ih =>
      intro f w hw
      show (xs.foldl _ (setAt f x bit)) w = f w
      rw [ih (setAt f x bit) w (fun h => hw (List.mem_cons_of_mem _ h))]
      have hne : w ≠ x := fun hh => hw (by simp [hh])
      simp [setAt, hne]

theorem foldl_setAtBit_mem (bit : Bool) :
    ∀ (ws : List Nat) (f : BasisFn) (w : Nat), w ∈ ws →
      (ws.foldl (fun g x => setAt g x bit) f) w = bit := by
  intro ws
  induction ws with
  | nil => intro _ w hw; cases hw
  | cons x xs ih =>
      intro f w hw
      show (xs.foldl _ (setAt f x bit)) w = bit
      by_cases hlater : w ∈ xs
      · exact ih (setAt f x bit) w hlater
      · rw [foldl_setAtBit_notMem bit xs (setAt f x bit) w hlater]
        have hx : w = x := by
          rcases List.mem_cons.mp hw with h | h
          · exact h
          · exact absurd h hlater
        simp [setAt, hx]

/-- ★★★★★ **READING A VALUE OUT OF A BAND WRITE.**  If every write to `w` agrees on `b`, the
    result at `w` is `b` — no `Nodup`, no ordering argument, because agreement is what matters. -/
theorem foldl_setAt_eq :
    ∀ (ps : List (Nat × Bool)) (f : BasisFn) (w : Nat) (b : Bool),
      (∃ q ∈ ps, q.1 = w) → (∀ q ∈ ps, q.1 = w → q.2 = b) →
      (ps.foldl (fun g p => setAt g p.1 p.2) f) w = b := by
  intro ps
  induction ps with
  | nil => intro _ _ _ hex _; obtain ⟨q, hq, _⟩ := hex; cases hq
  | cons p ps ih =>
      intro f w b hex hall
      by_cases hlater : ∃ q ∈ ps, q.1 = w
      · exact ih (setAt f p.1 p.2) w b hlater
          (fun q hq hqw => hall q (List.mem_cons_of_mem _ hq) hqw)
      · -- nothing later writes `w`, so `p` must be the write, and it agrees
        push_neg at hlater
        have hp : p.1 = w := by
          obtain ⟨q, hq, hqw⟩ := hex
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hqw
          · exact absurd hqw (hlater q hq')
        show (ps.foldl _ (setAt f p.1 p.2)) w = b
        rw [foldl_setAt_notMem ps _ w (fun q hq => hlater q hq)]
        rw [hp]
        simp [setAt]
        exact hall p (by simp) hp

/-! ## §7 ★★★★★★ THE INTEGER MODEL IS THE BIT MODEL — `flip` IS XOR

⚠⚠ `MeasAdder.prog` specifies its gadgets by an INTEGER-level model of what the gates do:

```
define flip(x, k)       = if bit(x, k) = 1 then x - 2^k else x + 2^k
define xorInto(x, k, v) = if v = 1 then flip(x, k) else x
define cxV(u, w, x)     = xorInto(x, w, bit(x, u))          -- CX u → w, on the integer x
define vFirst(x)        = cxV(2, 4, cxV(2, 3, ccxV(0, 1, 2, x)))
```

`vFirst` IS the body of `gidneyFirst` (`CCX(0,1,2); CX(2,3); CX(2,4)`), written arithmetically.  So
every MeasAdder row reduces to ONE bridge: the corpus's ARITHMETIC flip is the semantics' BITWISE
flip.  Without it a `basisOf` computation and a `define` value cannot be compared at all.

★ The `false` branch is the real content — adding `2^k` when bit `k` is clear cannot carry past it,
which needs the low `k+1` bits to be below `2^k` (`lowpart_lt`).  `Nat.testBit_two_pow_add_eq` and
`_gt` cover `j = k` and `j < k`; `j > k` is the case Mathlib does not have and is proved here by
splitting `x` at `2^(k+1)`.
★ The `true` branch then costs nothing: set `y := x ^^^ 2^k`, whose bit `k` is clear, and the
`false` branch gives `y + 2^k = x` — so `x - 2^k = y` is plain arithmetic, with no `2^k ≤ x` side
condition to discharge. -/

/-- with bit `k` clear, the low `k+1` bits of `x` are already below `2^k`. -/
theorem lowpart_lt (x k : Nat) (h : Nat.testBit x k = false) : x % 2^(k+1) < 2^k := by
  have hk : (0:Nat) < 2^k := Nat.two_pow_pos k
  have hbit : x / 2^k % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    have := of_decide_eq_false h
    omega
  have hdiv : x % 2^(k+1) / 2^k = 0 := by
    have : x % (2^k * 2) / 2^k = x / 2^k % 2 := Nat.mod_mul_right_div_self x (2^k) 2
    rw [pow_succ]
    rw [this, hbit]
  exact (Nat.div_eq_zero_iff_lt hk).mp hdiv

/-- ★★★★ bit `k` clear ⟹ adding `2^k` is XOR: no carry can escape bit `k`. -/
theorem add_two_pow_eq_xor (x k : Nat) (h : Nat.testBit x k = false) :
    x + 2^k = x ^^^ 2^k := by
  have hpow : (2:Nat)^(k+1) = 2 * 2^k := by rw [pow_succ]; ring
  have hlo : x % 2^(k+1) < 2^k := lowpart_lt x k h
  have hb1 : x % 2^(k+1) < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb2 : x % 2^(k+1) + 2^k < 2^(k+1) := by omega
  have e1 : 2^(k+1) * (x / 2^(k+1)) + x % 2^(k+1) = x := Nat.div_add_mod x (2^(k+1))
  have e2 : x + 2^k = 2^(k+1) * (x / 2^(k+1)) + (x % 2^(k+1) + 2^k) := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy j k with hj | rfl | hj
  · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hj]
    have : ¬ (k = j) := by omega
    simp [this]
  · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, h]
    simp
  · have key : (x + 2^k).testBit j = x.testBit j := by
      rw [e2, Nat.testBit_two_pow_mul_add _ hb2, if_neg (by omega)]
      conv_rhs => rw [← e1]
      rw [Nat.testBit_two_pow_mul_add _ hb1, if_neg (by omega)]
    rw [key]
    have : ¬ (k = j) := by omega
    simp [this]

/-- ★★★★★★ **`flip` IS XOR — both branches.**  The corpus writes a bit-flip as ARITHMETIC
    (`if bit(x,k)=1 then x - 2^k else x + 2^k`); every MeasAdder row needs it as `x ^^^ 2^k`.
    ★ The `true` branch needs no separate `2^k ≤ x` argument: set `y := x ^^^ 2^k`, note its bit `k`
    is clear, and the `false` branch gives `y + 2^k = x` — from which `x - 2^k = y` is arithmetic. -/
theorem flip_eq_xor (x k : Nat) :
    (if Nat.testBit x k then x - 2^k else x + 2^k) = x ^^^ 2^k := by
  cases h : Nat.testBit x k
  · simp only [Bool.false_eq_true, if_false]
    exact add_two_pow_eq_xor x k h
  · simp only [if_true]
    have hyk : Nat.testBit (x ^^^ 2^k) k = false := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow, h]; simp
    have hx : (x ^^^ 2^k) + 2^k = x := by
      rw [add_two_pow_eq_xor _ k hyk, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    omega

/-- …and therefore a flip changes exactly the one bit. -/
theorem testBit_flip (x k j : Nat) :
    Nat.testBit (x ^^^ 2^k) j = (Nat.testBit x j ^^ decide (k = j)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

/-- ★★★ the corpus spells a bit as `(e >> k) % 2`; the semantics spells it `Nat.testBit`.  Every
    `define` that reads a bit crosses this. -/
theorem div_mod_two_eq_bit (a k : Nat) :
    a / 2 ^ k % 2 = if Nat.testBit a k then 1 else 0 := by
  have h : Nat.testBit a k = decide (a / 2 ^ k % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : a / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [h]
  by_cases hh : a / 2 ^ k % 2 = 1
  · simp [hh]
  · simp [hh]; omega

/-- ★★ a SET bit bounds the number below — this is what discharges `valN_sub`'s `y ≤ x` on the
    `true` branch of `flip`, where the corpus writes `x - 2^k`. -/
theorem two_pow_le_of_testBit (x k : Nat) (h : Nat.testBit x k = true) : 2 ^ k ≤ x := by
  by_contra hc
  rw [Nat.testBit_lt_two_pow (by omega : x < 2 ^ k)] at h
  exact Bool.noConfusion h

/-! ## §8 ★★★★★★ THE NAT-VALUE CALCULUS — an `SExpr` THAT *MEANS* A NATURAL NUMBER

⚠⚠ **`toN` IS LOSSY, SO A `toN`-ONLY LEMMA CANNOT COMPOSE.**  Every corpus `define` computes on ℕ,
but `SExpr.evalF` computes in ℂ and `toN = ⌊·.re⌋.toNat` collapses everything negative to `0`.  A
`define` whose argument is ANOTHER `define` — `cxV(u,w,x) = xorInto(x, w, bit(x,u))` is the corpus's
own shape — needs the argument's ℂ VALUE, not its `toN`.  So the composable statement is the
ℂ-level one, `evalF … = (n : ℂ)`, and `toN` is read off at the very end (`valN_toN`).

★ THE PAYOFF: every arithmetic arm of `SExpr` gets ONE lemma here, and every `define` in every
corpus file is then a chain of them.  `MeasAdder`'s six `define`s cost six applications; nothing
about ℂ, `Int.fdiv` or `⌊·⌋` reaches a lane again.

⚠ `.sub` is the ONE arm with a SIDE CONDITION: ℂ subtraction is honest and ℕ subtraction is monus,
so they agree only under `y ≤ x`.  That is where `2^k ≤ x` enters the `flip` chain, discharged from
`Nat.testBit x k = true` by `two_pow_le_of_testBit` above. -/

theorem toI_cast (n : Nat) : toI ((n : ℂ)) = (n : ℤ) := by
  simp [toI]

theorem toN_cast (n : Nat) : toN ((n : ℂ)) = n := by
  simp [toN, toI]

/-- read a natural VALUE back out as a `toN` — the last step of every `define` chain. -/
theorem valN_toN {de : DefEnv} {fuel : Nat} {c : Ctx} {e : SExpr} {n : Nat}
    (h : SExpr.evalF de fuel c e = (n : ℂ)) : toN (SExpr.evalF de fuel c e) = n := by
  rw [h]; exact toN_cast n

theorem valN_lit (de : DefEnv) (fuel : Nat) (c : Ctx) (n : Nat) :
    SExpr.evalF de fuel c (SExpr.lit n) = (n : ℂ) := by
  simp only [SExpr.evalF]

theorem valN_var (de : DefEnv) (fuel : Nat) (c : Ctx) (s : String) (n : Nat)
    (h : c.lookupVar s = (n : ℂ)) : SExpr.evalF de fuel c (SExpr.var s) = (n : ℂ) := by
  simp only [SExpr.evalF]; exact h

theorem valN_add (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ)) :
    SExpr.evalF de fuel c (SExpr.add a b) = ((x + y : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]; push_cast; ring

theorem valN_mul (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ)) :
    SExpr.evalF de fuel c (SExpr.mul a b) = ((x * y : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]; push_cast; ring

/-- ⚠ THE ONE ARM WITH A SIDE CONDITION — ℂ subtraction is honest, ℕ subtraction is MONUS. -/
theorem valN_sub (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ))
    (hle : y ≤ x) :
    SExpr.evalF de fuel c (SExpr.sub a b) = ((x - y : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]
  rw [Nat.cast_sub hle]

theorem valN_pow (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x k : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (k : ℂ)) :
    SExpr.evalF de fuel c (SExpr.pow a b) = ((x ^ k : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb, toI_cast]
  rw [zpow_natCast]
  push_cast
  ring

theorem valN_mod (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ))
    (hy : 0 < y) :
    SExpr.evalF de fuel c (SExpr.mod a b) = ((x % y : Nat) : ℂ) := by
  have hyz : ((y : ℤ)) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [SExpr.evalF, ha, hb, toI_cast]
  rw [if_neg hyz]
  norm_cast

/-- ⚠ `>>` lowers to `Int.fdiv`, and `simp` will rewrite that to `Int./` before any bridge lemma
    fires — so the bridge goes INTO the `simp only` set, not after it. -/
theorem valN_shr (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x k : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (k : ℂ)) :
    SExpr.evalF de fuel c (SExpr.shr a b) = ((x / 2 ^ k : Nat) : ℂ) := by
  have key : Int.fdiv (x : ℤ) ((2 : ℤ) ^ k) = ((x / 2 ^ k : Nat) : ℤ) := by
    rw [show ((2 : ℤ) ^ k) = ((2 ^ k : Nat) : ℤ) by push_cast; ring, ← Int.ofNat_fdiv]
  simp only [SExpr.evalF, ha, hb, toI_cast, toN_cast, key]
  norm_cast

theorem valN_xor (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ)) :
    SExpr.evalF de fuel c (SExpr.xor a b) = ((Nat.xor x y : Nat) : ℂ) := by
  simp only [SExpr.evalF, ha, hb, toN_cast]

/-! ## §6d ★★★★★★ THE `requires` COLUMN, IN BOTH DIRECTIONS — **THE ONE CANONICAL COPY**

⚠⚠ **THESE FOUR CONSTRUCTORS WERE PROVED IN FOUR FILES, TEN COPIES, BYTE FOR BYTE**
(`Audit/Vanilla/ProgramRow.lean`, `Corpus/Grover/Proof.lean`, `Corpus/Lookup/Proof.lean`, and —
under the primed names `holds_eq'`/`holds_ne'` a NAME-keyed duplicate scan cannot see —
`Corpus/Lookup/SegCohFreeOffsets.lean`).  That last file's own docstring named the cause:
*"`=` and `≠` are only in `Audit/Vanilla/ProgramRow.lean`, so they are re-stated here rather than
importing the Shor lane into the Lookup one."*  The lanes were right to refuse the cross-import;
what was missing is a SHARED HOME, and this is it — beside the `valN_*` family they are stated over.

★ AND THE ELIMINATORS ARE NEW.  The tree could only ever SATISFY a `requires` (the anti-vacuity
witnesses); reading one back out — which is what a row must do to use its own precondition instead
of restating it in ℕ — had no lemma at all.  See `Audit/Vanilla/RequiresDecode.lean`.

⚠ `SProp'.holds` compares at **ℤ** (`CmpOp.rel` over `toI`), which is precisely why a ℕ
restatement of a conjunct is a DIFFERENT proposition that happens to read the same. -/

theorem holds_le (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (hab : a ≤ b) : SProp'.holds de fuel c (SProp'.cmp CmpOp.le l r) := by
  simp only [SProp'.holds, hl, hr, toI_cast]
  show ((a : Nat) : ℤ) ≤ ((b : Nat) : ℤ)
  exact_mod_cast hab

theorem holds_lt (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (hab : a < b) : SProp'.holds de fuel c (SProp'.cmp CmpOp.lt l r) := by
  simp only [SProp'.holds, hl, hr, toI_cast]
  show ((a : Nat) : ℤ) < ((b : Nat) : ℤ)
  exact_mod_cast hab

theorem holds_eq (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (hab : a = b) : SProp'.holds de fuel c (SProp'.cmp CmpOp.eq l r) := by
  simp only [SProp'.holds, hl, hr, toI_cast]
  show ((a : Nat) : ℤ) = ((b : Nat) : ℤ)
  exact_mod_cast hab

theorem holds_ne (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (hab : a ≠ b) : SProp'.holds de fuel c (SProp'.cmp CmpOp.ne l r) := by
  simp only [SProp'.holds, hl, hr, toI_cast]
  show ((a : Nat) : ℤ) ≠ ((b : Nat) : ℤ)
  exact_mod_cast hab

/-- ★★★★★ **READING A `≤` CONJUNCT BACK OUT.**  ⚠ `CmpOp.rel` does not unfold under
    `exact_mod_cast`; the ℤ ascription is what forces it. -/
theorem le_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (h : SProp'.holds de fuel c (SProp'.cmp CmpOp.le l r)) : a ≤ b := by
  simp only [SProp'.holds, hl, hr, toI_cast] at h
  have h' : ((a : Nat) : ℤ) ≤ ((b : Nat) : ℤ) := h
  exact_mod_cast h'

theorem lt_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (h : SProp'.holds de fuel c (SProp'.cmp CmpOp.lt l r)) : a < b := by
  simp only [SProp'.holds, hl, hr, toI_cast] at h
  have h' : ((a : Nat) : ℤ) < ((b : Nat) : ℤ) := h
  exact_mod_cast h'

theorem eq_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (h : SProp'.holds de fuel c (SProp'.cmp CmpOp.eq l r)) : a = b := by
  simp only [SProp'.holds, hl, hr, toI_cast] at h
  have h' : ((a : Nat) : ℤ) = ((b : Nat) : ℤ) := h
  exact_mod_cast h'

theorem ne_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : Nat)
    (hl : SExpr.evalF de fuel c l = ((a : Nat) : ℂ)) (hr : SExpr.evalF de fuel c r = ((b : Nat) : ℂ))
    (h : SProp'.holds de fuel c (SProp'.cmp CmpOp.ne l r)) : a ≠ b := by
  simp only [SProp'.holds, hl, hr, toI_cast] at h
  have h' : ((a : Nat) : ℤ) ≠ ((b : Nat) : ℤ) := h
  exact_mod_cast h'

/-- ★ the `=`-tested conditional.  `cmpHolds .eq` compares in ℂ, and `Nat.cast_inj` is what makes
    that the SAME test as the ℕ one — which is the whole reason a lane may reason on ℕ. -/
theorem valN_iteCmp_eq (de : DefEnv) (fuel : Nat) (c : Ctx) (l r a b : SExpr) (x y n : Nat)
    (hl : SExpr.evalF de fuel c l = (x : ℂ)) (hr : SExpr.evalF de fuel c r = (y : ℂ))
    (hthen : x = y → SExpr.evalF de fuel c a = (n : ℂ))
    (helse : ¬ x = y → SExpr.evalF de fuel c b = (n : ℂ)) :
    SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.eq l r a b) = (n : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.eq l r a b)
      = if cmpHolds CmpOp.eq (SExpr.evalF de fuel c l) (SExpr.evalF de fuel c r)
        then SExpr.evalF de fuel c a else SExpr.evalF de fuel c b := by
    conv_lhs => rw [SExpr.evalF]
  have hc : cmpHolds CmpOp.eq ((x : Nat) : ℂ) ((y : Nat) : ℂ) = decide (x = y) := by
    simp [cmpHolds]
  rw [hstep, hl, hr, hc]
  by_cases h : x = y
  · rw [if_pos (by simp [h])]; exact hthen h
  · rw [if_neg (by simp [h])]; exact helse h

/-- ★★★ `//` AS A VALUE — floor division.

⚠ HAD NO CONSUMER UNTIL NOW.  `Shor.prog`'s `cfDen` is the first `define` in the corpus to use
`//` (`cfDen(k+1,o,d,qp,qc) = … cfDen(k, d, o % d, qc, ((o // d) * qc) + qp)`), so the `.fdiv` arm
of `SExpr.evalF` had no `valN_` eliminator.  Same shape as `valN_mod`: the arm guards on `y = 0`,
so `0 < y` is required, and the `Int.fdiv` bridge goes INTO the rewrite the way `valN_shr` does. -/
theorem valN_fdiv (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ))
    (hy : 0 < y) :
    SExpr.evalF de fuel c (SExpr.fdiv a b) = ((x / y : Nat) : ℂ) := by
  have hyz : ((y : ℤ)) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [SExpr.evalF, ha, hb, toI_cast]
  rw [if_neg hyz, ← Int.ofNat_fdiv]
  norm_cast

/-- ★★★ THE `≠`-TESTED CONDITIONAL AS A VALUE.

⚠ ALSO HAD NO CONSUMER: `.iteCmp CmpOp.ne` appears in no Lean file today.  `Shor.prog`'s
`ofIter` is its first — it tests `ofIter(k,…) ≠ 0` where SQIR's `OF_post'` tests `= 0` with the
branches swapped, so this eliminator is what lets the two be reconciled without restating either. -/
theorem valN_iteCmp_ne (de : DefEnv) (fuel : Nat) (c : Ctx) (l r a b : SExpr) (x y n : Nat)
    (hl : SExpr.evalF de fuel c l = (x : ℂ)) (hr : SExpr.evalF de fuel c r = (y : ℂ))
    (hthen : ¬ x = y → SExpr.evalF de fuel c a = (n : ℂ))
    (helse : x = y → SExpr.evalF de fuel c b = (n : ℂ)) :
    SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.ne l r a b) = (n : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.ne l r a b)
      = if cmpHolds CmpOp.ne (SExpr.evalF de fuel c l) (SExpr.evalF de fuel c r)
        then SExpr.evalF de fuel c a else SExpr.evalF de fuel c b := by
    conv_lhs => rw [SExpr.evalF]
  have hc : cmpHolds CmpOp.ne ((x : Nat) : ℂ) ((y : Nat) : ℂ) = decide (¬ x = y) := by
    simp [cmpHolds]
  rw [hstep, hl, hr, hc]
  by_cases h : x = y
  · rw [if_neg (by simp [h])]; exact helse h
  · rw [if_pos (by simp [h])]; exact hthen h

/-! ### §8a ★★★★★ `bit` — the corpus's ONE bit-extraction `define`, as a value

⚠ MOVED HERE FROM `Audit/Vanilla/Proof.lean` on 2026-08-23. It was already written generically ("over
ANY `DefEnv` that declares it — one derivation, two files") and it uses NOTHING but §7's
`div_mod_two_eq_bit` and §8's `valN_*`, all of which live here. `primer`, `Grover`,
`MeasAdder` and `Shor` all declare the same `define bit(e, k) = (e >> k) % 2`, so Rail is its
home; leaving it in `Shor` made it unreachable from `Primer`, which imports Rail and not Shor. -/

def bitN (e k : Nat) : Nat := if Nat.testBit e k then 1 else 0

/-- ★ `bit` IS 0 OR 1.  ⚠ Lives HERE, with the `bitN` it is about, not in whichever lane needed
it first: `GE2021.prog`'s `xorBitAt` chain and its `ppSpec` product both spend it, and a
ℕ-subtraction side condition somewhere else will want it next. -/
theorem bitN_lt_two (x k : Nat) : bitN x k < 2 := by
  unfold bitN; cases Nat.testBit x k <;> decide

/-- ★★★★★ `bit` AS A VALUE, over ANY `DefEnv` that declares it. -/
theorem bit_value_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (A K : SExpr) (a k : Nat)
    (ha : SExpr.evalF de F c A = (a : ℂ))
    (hk : SExpr.evalF de F c K = (k : ℂ)) :
    SExpr.evalF de (F+1) c (SExpr.app "bit" [A, K]) = ((bitN a k : Nat) : ℂ) := by
  have hunf : SExpr.evalF de (F+1) c (SExpr.app "bit" [A, K])
      = SExpr.evalF de F
          { c with vars := [("e", SExpr.evalF de F c A),
                            ("k", SExpr.evalF de F c K)] ++ c.vars }
          (SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2)) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hlk]
    rfl
  rw [hunf, ha, hk]
  set c' : Ctx := { c with vars := [("e", (a:ℂ)), ("k", (k:ℂ))] ++ c.vars } with hc'
  rw [valN_mod de F c' _ _ (a / 2 ^ k) 2
        (valN_shr de F c' _ _ a k (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
        (valN_lit _ _ _ _) (by norm_num)]
  rw [div_mod_two_eq_bit]
  rfl

/-! ### §8a′ ★★★★★ `xorN` — the corpus's low-`k` bitwise XOR, over ANY `DefEnv`

★ MOVED HERE FROM `Audit/Vanilla/Proof.lean` on 2026-08-23, for the reason §8a records for
`bit_value_gen`: a `DefEnv`-GENERAL value chain kept in ONE corpus's proof file is unreachable from
the others.  `primer` / `Grover` / `MeasAdder` / `Shor` and
`FormalRV/Arithmetic/Adder/{cuccaro,gidney}.prog` all declare the same
`define xorN(k+1,x,y) = xorN(k,x,y) + ((bit(x,k) ⊕ bit(y,k)) * 2^k)`, and `Corpus/Primer/Proof.lean`
imports Rail and NOT Shor — so the chain had to live on the shared rail or be copied per file.

⚠ The `shDefs` INSTANCES (`xorN_lookup`, `sh_xorN_unfold`, `sh_xorN_value`,
`sh_xorN_value_is_satisfiable`) STAY in the Shor file: they name that file's own `DefEnv` and
belong with it, exactly as `sh_bit_value` stayed behind when §8a moved. -/

def xorNN : Nat → Nat → Nat → Nat
  | 0,     _, _ => 0
  | k + 1, x, y => xorNN k x y + (Nat.xor (bitN x k) (bitN y k)) * 2^k

abbrev xorNBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
    (SExpr.add (SExpr.app "xorN" [SExpr.sub (.var "k") (.lit 1), .var "x", .var "y"])
      (SExpr.mul
        (SExpr.xor (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
                   (SExpr.app "bit" [.var "y", SExpr.sub (.var "k") (.lit 1)]))
        (SExpr.pow (.lit 2) (SExpr.sub (.var "k") (.lit 1)))))

/-! ### ★★ THE VALUE CHAIN, OVER **ANY** `DefEnv` THAT DECLARES THESE TWO `define`s

⚠⚠ **THIS WAS `shDefs`-SPECIFIC, AND THAT BLOCKED THE `FormalRV/Arithmetic/` PORT.**  Every `.prog`
declaring the same `define bit` / `define xorN` — `Shor.prog`, `Grover.prog`, and now
`FormalRV/Arithmetic/Adder/cuccaro.prog` — needs this chain, and a per-file copy would be a second
rail for one lemma.  Generalising costs TWO HYPOTHESES AND NO PROOF CHANGE; the `shDefs` versions
below are instances, exactly as `sh_bit_value` is of `bit_value_gen`.

★ `xorNN`, `xorNN_lt`, `bitN_xor_eq` and `testBit_xorNN` were already `DefEnv`-free — they are
statements about `Nat`, not about a parse — so only these two needed the treatment. -/

theorem xorN_unfold_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "xorN")
      = some ("xorN", { params := ["k","x","y"], body := xorNBody }))
    (F : Nat) (c : Ctx) (K X Y : SExpr) :
    SExpr.evalF de (F+1) c (SExpr.app "xorN" [K, X, Y])
      = SExpr.evalF de F
          { c with vars := [("k", SExpr.evalF de F c K),
                            ("x", SExpr.evalF de F c X),
                            ("y", SExpr.evalF de F c Y)] ++ c.vars }
          xorNBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]
  rfl

/-! ### ★★★★★★ **`_at` vs `_gen` — WHY THE WEAKER HYPOTHESIS EXISTS** (2026-08-25)

⚠⚠ **A `∀ f` ARGUMENT HYPOTHESIS CANNOT BE MET BY A *NESTED* `define`, EVER.**  `xorN_value_gen`
demanded `∀ f, SExpr.evalF de f c Ye = y` — true of a VARIABLE (a lookup ignores fuel) and of a
literal, and FALSE of `andN(n, u, v)`, which evaluates to `0` at small fuel because `.app` is the
one fuel-consuming arm (§3).  So a block whose `ensures` is `xorN(n, t, andN(n, a, b))` — Cain–Xu's
`qclaInitG` and `qclaMask`, i.e. **every CCX row** — could not use the chain at all.

★ THE PROOF NEVER NEEDED `∀ f`.  It consumes each argument at exactly ONE fuel, `F + k`, and the
recursive call re-supplies its own hypotheses as VARIABLE lookups (which are `∀ f`).  So the
`_at` form below is the same proof with the honest hypothesis, and `_gen` is a one-line corollary
that instantiates it — every existing caller keeps working unchanged.

⇒ **When an `ensures` nests one `define` inside another, use `_at` and count the fuel: the OUTER
call needs its argument at `F + k`, and the INNER chain delivers at `F' + (k+1)`, so the outer fuel
is one higher than it looks.**
-/
/-- ★★★★★ `xorN` AS A VALUE.  Fuel `F + (k+1)`: entering costs 1 and the recursive call sits at
    the SAME depth as the two `bit` calls, so the bound grows by ONE per level (unlike `vCas`, whose
    nested `cxV` cost 2). -/

theorem xorN_value_at (de : DefEnv)
    (hlkX : de.find? (fun p => p.1 == "xorN")
      = some ("xorN", { params := ["k","x","y"], body := xorNBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      SExpr.evalF de (F + k) c Ke = (k : ℂ) →
      SExpr.evalF de (F + k) c Xe = (x : ℂ) →
      SExpr.evalF de (F + k) c Ye = (y : ℂ) →
      SExpr.evalF de (F + (k+1)) c (SExpr.app "xorN" [Ke, Xe, Ye])
        = ((xorNN k x y : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Xe Ye hK _ _
      simp only [Nat.add_zero] at hK
      have hf : F + (0+1) = F + 1 := by omega
      rw [hf, xorN_unfold_gen de hlkX F c Ke Xe Ye, hK]
      set c' : Ctx := { c with vars := [("k", ((0:Nat):ℂ)),
                                        ("x", SExpr.evalF de F c Xe),
                                        ("y", SExpr.evalF de F c Ye)] ++ c.vars } with hc'
      refine valN_iteCmp_eq de F c' _ _ _ _ 0 0 (xorNN 0 x y)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact valN_lit _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke Xe Ye hK hX hY
      have hf : F + (K+1+1) = (F + (K+1)) + 1 := by omega
      rw [hf, xorN_unfold_gen de hlkX (F + (K+1)) c Ke Xe Ye, hK, hX, hY]
      set c' : Ctx := { c with vars := [("k", ((K+1:Nat):ℂ)), ("x", (x:ℂ)), ("y", (y:ℂ))]
                              ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF de f c' (SExpr.var "k") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF de f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvy : ∀ f, SExpr.evalF de f c' (SExpr.var "y") = ((y:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF de f c' (SExpr.sub (.var "k") (.lit 1)) = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub de f c' (.var "k") (.lit 1) (K+1) 1 (hvk f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "xorN" [SExpr.sub (.var "k") (.lit 1), .var "x", .var "y"])
          = ((xorNN K x y : Nat) : ℂ) := ih F c' _ _ _ (hpred _) (hvx _) (hvy _)
      have hbx : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN x K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen de hlkB (F+K) c' _ _ x K (hvx _) (hpred _)
      have hby : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "bit" [.var "y", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN y K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen de hlkB (F+K) c' _ _ y K (hvy _) (hpred _)
      refine valN_iteCmp_eq de (F + (K+1)) c' _ _ _ _ (K+1) 0 (xorNN (K+1) x y)
        (hvk _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        exact valN_add _ _ _ _ _ (xorNN K x y) ((Nat.xor (bitN x K) (bitN y K)) * 2^K) hrec
          (valN_mul _ _ _ _ _ _ _ (valN_xor _ _ _ _ _ _ _ hbx hby)
            (valN_pow _ _ _ _ _ 2 K (valN_lit _ _ _ _) (hpred _)))


/-- ★ the `∀ f` form, kept so every existing caller (`CorpusShor`, `CorpusArithCuccaro`,
`CorpusArithGidney`, …) is unchanged.  It is `xorN_value_at` with each hypothesis instantiated at
the one fuel the proof uses. -/
theorem xorN_value_gen (de : DefEnv)
    (hlkX : de.find? (fun p => p.1 == "xorN")
      = some ("xorN", { params := ["k","x","y"], body := xorNBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      (∀ f, SExpr.evalF de f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF de f c Xe = (x : ℂ)) →
      (∀ f, SExpr.evalF de f c Ye = (y : ℂ)) →
      SExpr.evalF de (F + (k+1)) c (SExpr.app "xorN" [Ke, Xe, Ye])
        = ((xorNN k x y : Nat) : ℂ) :=
  fun k F c Ke Xe Ye hK hX hY =>
    xorN_value_at de hlkX hlkB x y k F c Ke Xe Ye (hK _) (hX _) (hY _)

/-! ## the BIT characterisation — what a row actually reads -/

theorem xorNN_lt (k x y : Nat) : xorNN k x y < 2^k := by
  induction k with
  | zero => simp [xorNN]
  | succ m ih =>
      have hb : Nat.xor (bitN x m) (bitN y m) ≤ 1 := by
        unfold bitN
        cases Nat.testBit x m <;> cases Nat.testBit y m <;> decide
      have : (2:Nat)^(m+1) = 2^m + 2^m := by rw [pow_succ]; ring
      show xorNN m x y + (Nat.xor (bitN x m) (bitN y m)) * 2^m < 2^(m+1)
      have := Nat.mul_le_mul_right (2^m) hb
      omega

/-- the `Nat`-valued xor of two BITS is the `Bool` xor, as a 0/1 literal. -/
theorem bitN_xor_eq (x y k : Nat) :
    Nat.xor (bitN x k) (bitN y k)
      = if (Nat.testBit x k ^^ Nat.testBit y k) then 1 else 0 := by
  unfold bitN
  cases Nat.testBit x k <;> cases Nat.testBit y k <;> rfl

/-- ★★★★★ **`xorN k x y` IS THE LOW-`k` BITWISE XOR.**  Bit `j < k` is `x_j ⊕ y_j`.  This is the
    form the corpus's `ensures` cells are written in. -/
theorem testBit_xorNN (x y : Nat) :
    ∀ (k j : Nat), j < k → Nat.testBit (xorNN k x y) j = (Nat.testBit x j ^^ Nat.testBit y j) := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ m ih =>
      intro j hj
      have hlt : xorNN m x y < 2^m := xorNN_lt m x y
      show Nat.testBit (xorNN m x y + (Nat.xor (bitN x m) (bitN y m)) * 2^m) j = _
      rw [bitN_xor_eq]
      by_cases hb : (Nat.testBit x m ^^ Nat.testBit y m) = true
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

/-! ### §8a‴ ★★★★★★ A WORD BUILT FROM AN ARBITRARY BIT FAMILY

⚠⚠ **`xorNN` ABOVE IS THIS, AT ONE FAMILY.**  So is `andNN` below, and so is `CainXu2026.prog`'s
`cWordPG(n, p, g) = Σ j < n+1 . cFromPG(j, p, g) * 2^j`.  Each was about to grow its own
`_lt` / `testBit_` pair by copy — three copies of one induction.  ★ THE GENERAL ONE IS HERE; when
`xorNN` or `andNN` is next touched, DERIVE it from `bitWord` rather than editing its copy.

★ The two facts a row actually spends are `testBit_bitWord` (bit `j < w` is `b j`) and
`testBit_bitWord_high` (everything at or above `w` is clear) — a band's `ensures` needs BOTH,
because `writeBits` fixes the band and the `assumes` fixes the rest. -/

/-- bit `j` of `bitWord b w` is `b j` for `j < w`, and `false` above. -/
def bitWord (b : Nat → Bool) : Nat → Nat
  | 0     => 0
  | w + 1 => bitWord b w + (if b w then 2 ^ w else 0)

@[simp] theorem bitWord_zero (b : Nat → Bool) : bitWord b 0 = 0 := rfl

theorem bitWord_succ (b : Nat → Bool) (w : Nat) :
    bitWord b (w + 1) = bitWord b w + (if b w then 2 ^ w else 0) := rfl

theorem bitWord_lt (b : Nat → Bool) : ∀ w, bitWord b w < 2 ^ w := by
  intro w
  induction w with
  | zero => simp
  | succ m ih =>
      rw [bitWord_succ, pow_succ]
      cases b m <;> simp <;> omega

theorem testBit_bitWord (b : Nat → Bool) :
    ∀ w j, j < w → Nat.testBit (bitWord b w) j = b j := by
  intro w
  induction w with
  | zero => intro j hj; omega
  | succ m ih =>
      intro j hj
      have hlt : bitWord b m < 2 ^ m := bitWord_lt b m
      rw [bitWord_succ]
      cases hb : b m
      · rw [if_neg (by simp), Nat.add_zero]
        by_cases hjm : j = m
        · subst hjm; rw [Nat.testBit_lt_two_pow hlt, hb]
        · exact ih j (by omega)
      · rw [if_pos (by simp), Nat.add_comm]
        by_cases hjm : j = m
        · subst hjm; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hb]; rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega : j < m)]; exact ih j (by omega)

theorem testBit_bitWord_high (b : Nat → Bool) (w j : Nat) (hj : w ≤ j) :
    Nat.testBit (bitWord b w) j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitWord_lt b w) (Nat.pow_le_pow_right (by omega) hj))

/-- \u26a0\u26a0 ANTI-VACUITY, AND AT A FAMILY THAT IS NOT CONSTANT: `bitWord` of "bit 1 only" over
    three positions is `2`, not `0` and not `7`. -/
theorem bitWord_is_satisfiable :
    bitWord (fun j => decide (j = 1)) 3 = 2
      ∧ Nat.testBit (bitWord (fun j => decide (j = 1)) 3) 1 = true
      ∧ Nat.testBit (bitWord (fun j => decide (j = 1)) 3) 5 = false := by
  refine ⟨by decide, by decide, testBit_bitWord_high _ 3 5 (by omega)⟩

/-! ### §8a″ ★★★★★ `andN` — the corpus's low-`k` bitwise AND, over ANY `DefEnv`

★ ADDED 2026-08-25, and it belongs HERE for exactly the reason §8a′ records for `xorN`: **two
`.prog` files already declare `andN` and NOTHING in the tree could read it** —
`FormalRV/Arithmetic/RippleCarryAdder/gidney.prog:8-9` and
`FormalRV/Audit/CainXu2026/CainXu2026.prog:48-49`.  Their bodies are the SAME term: the second
writes `bit(x,k) * bit(y,k) * 2^k` and the first `(bit(x,k) * bit(y,k)) * 2^k`, and `*` is
left-associative, so both parse to `mul (mul bit bit) (pow 2 k)`.  A per-file copy would have been
a second rail for one lemma.

⚠ THE CONSUMERS ARE THE CCX ROWS.  A `for … CCX(a, b, t)` writes `t ⊕= a·b`, so its `ensures` is
`xorN(n, t, andN(n, a, b))` — Cain–Xu's `qclaInitG` and `qclaMask` are both exactly that shape.
Without this section neither can even evaluate its `ensures`, and an unresolved `define` evaluates
to `0` SILENTLY (§3), so a row written without it would be green about the constant zero.

★ `andNN`, `andNN_lt` and `testBit_andNN` are `DefEnv`-FREE — they are statements about `Nat` — so
only the unfold and the value chain carry a `DefEnv`, exactly as in §8a′. -/

def andNN : Nat → Nat → Nat → Nat
  | 0,     _, _ => 0
  | k + 1, x, y => andNN k x y + (bitN x k * bitN y k) * 2^k

abbrev andNBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
    (SExpr.add (SExpr.app "andN" [SExpr.sub (.var "k") (.lit 1), .var "x", .var "y"])
      (SExpr.mul
        (SExpr.mul (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
                   (SExpr.app "bit" [.var "y", SExpr.sub (.var "k") (.lit 1)]))
        (SExpr.pow (.lit 2) (SExpr.sub (.var "k") (.lit 1)))))

theorem andN_unfold_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "andN")
      = some ("andN", { params := ["k","x","y"], body := andNBody }))
    (F : Nat) (c : Ctx) (K X Y : SExpr) :
    SExpr.evalF de (F+1) c (SExpr.app "andN" [K, X, Y])
      = SExpr.evalF de F
          { c with vars := [("k", SExpr.evalF de F c K),
                            ("x", SExpr.evalF de F c X),
                            ("y", SExpr.evalF de F c Y)] ++ c.vars }
          andNBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]
  rfl

/-- ★★★★★ `andN` AS A VALUE.  ⚠ Fuel `F + (k+1)` — the same accounting §8a′ pays: entering costs
    one and the recursive call sits at the SAME depth as the two `bit` calls, so the bound grows by
    ONE per level. -/
theorem andN_value_at (de : DefEnv)
    (hlkA : de.find? (fun p => p.1 == "andN")
      = some ("andN", { params := ["k","x","y"], body := andNBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      SExpr.evalF de (F + k) c Ke = (k : ℂ) →
      SExpr.evalF de (F + k) c Xe = (x : ℂ) →
      SExpr.evalF de (F + k) c Ye = (y : ℂ) →
      SExpr.evalF de (F + (k+1)) c (SExpr.app "andN" [Ke, Xe, Ye])
        = ((andNN k x y : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Xe Ye hK _ _
      simp only [Nat.add_zero] at hK
      have hf : F + (0+1) = F + 1 := by omega
      rw [hf, andN_unfold_gen de hlkA F c Ke Xe Ye, hK]
      set c' : Ctx := { c with vars := [("k", ((0:Nat):ℂ)),
                                        ("x", SExpr.evalF de F c Xe),
                                        ("y", SExpr.evalF de F c Ye)] ++ c.vars } with hc'
      refine valN_iteCmp_eq de F c' _ _ _ _ 0 0 (andNN 0 x y)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact valN_lit _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke Xe Ye hK hX hY
      have hf : F + (K+1+1) = (F + (K+1)) + 1 := by omega
      rw [hf, andN_unfold_gen de hlkA (F + (K+1)) c Ke Xe Ye, hK, hX, hY]
      set c' : Ctx := { c with vars := [("k", ((K+1:Nat):ℂ)), ("x", (x:ℂ)), ("y", (y:ℂ))]
                              ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF de f c' (SExpr.var "k") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF de f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvy : ∀ f, SExpr.evalF de f c' (SExpr.var "y") = ((y:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF de f c' (SExpr.sub (.var "k") (.lit 1)) = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub de f c' (.var "k") (.lit 1) (K+1) 1 (hvk f)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      have hrec : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "andN" [SExpr.sub (.var "k") (.lit 1), .var "x", .var "y"])
          = ((andNN K x y : Nat) : ℂ) := ih F c' _ _ _ (hpred _) (hvx _) (hvy _)
      have hbx : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN x K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen de hlkB (F+K) c' _ _ x K (hvx _) (hpred _)
      have hby : SExpr.evalF de (F + (K+1)) c'
          (SExpr.app "bit" [.var "y", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN y K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact bit_value_gen de hlkB (F+K) c' _ _ y K (hvy _) (hpred _)
      refine valN_iteCmp_eq de (F + (K+1)) c' _ _ _ _ (K+1) 0 (andNN (K+1) x y)
        (hvk _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        exact valN_add _ _ _ _ _ (andNN K x y) ((bitN x K * bitN y K) * 2^K) hrec
          (valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ hbx hby)
            (valN_pow _ _ _ _ _ 2 K (valN_lit _ _ _ _) (hpred _)))


/-- ★ the `∀ f` form of §8a″, for symmetry with `xorN_value_gen`. -/
theorem andN_value_gen (de : DefEnv)
    (hlkA : de.find? (fun p => p.1 == "andN")
      = some ("andN", { params := ["k","x","y"], body := andNBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (x y : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Xe Ye : SExpr),
      (∀ f, SExpr.evalF de f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF de f c Xe = (x : ℂ)) →
      (∀ f, SExpr.evalF de f c Ye = (y : ℂ)) →
      SExpr.evalF de (F + (k+1)) c (SExpr.app "andN" [Ke, Xe, Ye])
        = ((andNN k x y : Nat) : ℂ) :=
  fun k F c Ke Xe Ye hK hX hY =>
    andN_value_at de hlkA hlkB x y k F c Ke Xe Ye (hK _) (hX _) (hY _)

theorem andNN_lt (k x y : Nat) : andNN k x y < 2^k := by
  induction k with
  | zero => simp [andNN]
  | succ m ih =>
      have hb : bitN x m * bitN y m ≤ 1 := by
        unfold bitN
        cases Nat.testBit x m <;> cases Nat.testBit y m <;> decide
      have : (2:Nat)^(m+1) = 2^m + 2^m := by rw [pow_succ]; ring
      show andNN m x y + (bitN x m * bitN y m) * 2^m < 2^(m+1)
      have := Nat.mul_le_mul_right (2^m) hb
      omega

/-- the `Nat`-valued product of two BITS is the `Bool` and, as a 0/1 literal. -/
theorem bitN_and_eq (x y k : Nat) :
    bitN x k * bitN y k = if (Nat.testBit x k && Nat.testBit y k) then 1 else 0 := by
  unfold bitN
  cases Nat.testBit x k <;> cases Nat.testBit y k <;> rfl

/-- ★★★★★ **`andN k x y` IS THE LOW-`k` BITWISE AND.**  Bit `j < k` is `x_j ∧ y_j`.  The exact
    twin of `testBit_xorNN`, and the form a CCX row's `ensures` is written in. -/
theorem testBit_andNN (x y : Nat) :
    ∀ (k j : Nat), j < k → Nat.testBit (andNN k x y) j = (Nat.testBit x j && Nat.testBit y j) := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ m ih =>
      intro j hj
      have hlt : andNN m x y < 2^m := andNN_lt m x y
      show Nat.testBit (andNN m x y + (bitN x m * bitN y m) * 2^m) j = _
      rw [bitN_and_eq]
      by_cases hb : (Nat.testBit x m && Nat.testBit y m) = true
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

/-- ⚠⚠ ANTI-VACUITY for §8a″: it COMPUTES, and it computes something a typo would get wrong.
    `andN 4 0b1100 0b1010 = 0b1000 = 8` — the two operands share exactly bit 3. -/
theorem andNN_is_satisfiable : andNN 4 12 10 = 8 := by decide

/-! ### §8b the Σ ARM

⚠⚠ **THE `.sum` ARM FOLDS OVER A `List ℂ`, NOT A `List Nat` — AND THE `.prog` GRAMMAR NEVER SAYS
SO.**  `QParamExpr.lean:409` reads

```
| f, c, .sum v bd bo => (List.range n).foldl (fun acc k => acc + evalF de f (c.withVar v (k : ℂ)) bo) 0
```

and the `(k : ℂ)` is a type ASCRIPTION, so the elaborator assigns the fold's element type `ℂ` and
COERCES `List.range n` to `List ℂ` — the binder `k` is a complex number, and the list arrives as
`do let a ← List.range n; pure ↑a`.  A Σ lemma stated over `List Nat` therefore does not match, and
neither does one stated over `.map`: the bridge is `simp [List.map_eq_flatMap]`.  Paid for once;
this is why §8 had no Σ arm.

★ Needed by every Σ-`define` in the corpus — `Grover`'s `andChainOut`, `Shor`'s `majWord` /
`popc` / `nzCnt`, `primer`'s `popCountBelow`. -/

/-- the ℂ fold of a ℕ-valued body IS the ℕ fold, cast — the induction the Σ arm needs.
    ⚠ BOUNDED: `hg` is required only ON THE LIST.  See `valN_sum`. -/
theorem foldl_add_castC (bo : ℂ → ℂ) (g : Nat → Nat) :
    ∀ (L : List Nat), (∀ k ∈ L, bo ((k : Nat) : ℂ) = ((g k : Nat) : ℂ)) → ∀ (a : Nat),
      (L.map (fun x : Nat => ((x : Nat) : ℂ))).foldl (fun acc k => acc + bo k) ((a : Nat) : ℂ)
        = ((L.foldl (fun acc k => acc + g k) a : Nat) : ℂ) := by
  intro L
  induction L with
  | nil => intro _ a; rfl
  | cons k ks ih =>
      intro hg a
      show (ks.map _).foldl _ (((a : Nat) : ℂ) + bo ((k : Nat) : ℂ)) = _
      rw [hg k (by simp), ← Nat.cast_add]
      exact ih (fun j hj => hg j (List.mem_cons_of_mem _ hj)) (a + g k)

/-- ★★★★★ **THE Σ ARM.**  A `Σ v < bd . bo` whose body means a natural number means the ℕ fold.

⚠⚠ **`hbo` IS BOUNDED BY `k < n`, AND THE FIRST REAL CONSUMER PROVED WHY.**  As first shipped this
asked for `∀ k`, exactly the over-strength §5's loop rule had.  `Shor.prog`'s `majWord` is
`Σ i < n . (carryAt(i,…) ⊕ bit(u,i)) * 2^i`, and `carryAt i` needs fuel `2*i+1`: at the body's fuel
the equation holds for `i < n` and is FALSE beyond it.  An unbounded `hbo` is unmeetable by any
fuel-bounded body — i.e. by every recursive `define` in the corpus. -/
theorem valN_sum (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String) (bd bo : SExpr)
    (n : Nat) (g : Nat → Nat)
    (hbd : SExpr.evalF de fuel c bd = (n : ℂ))
    (hbo : ∀ k : Nat, k < n →
      SExpr.evalF de fuel (c.withVar v ((k : Nat) : ℂ)) bo = ((g k : Nat) : ℂ)) :
    SExpr.evalF de fuel c (SExpr.sum v bd bo)
      = (((List.range n).foldl (fun acc k => acc + g k) 0 : Nat) : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.sum v bd bo)
      = ((List.range (toN (SExpr.evalF de fuel c bd))).map (fun x : Nat => ((x : Nat) : ℂ))).foldl
          (fun acc (k : ℂ) => acc + SExpr.evalF de fuel (c.withVar v k) bo) 0 := by
    conv_lhs => rw [SExpr.evalF]
    simp [List.map_eq_flatMap]
  rw [hstep, valN_toN hbd]
  have h := foldl_add_castC (fun z => SExpr.evalF de fuel (c.withVar v z) bo) g
    (List.range n) (fun k hk => hbo k (List.mem_range.mp hk)) 0
  simpa using h

/-- ⚠⚠ ANTI-VACUITY for §8b: it COMPUTES — `Σ i < 3 . i` is `3`. -/
theorem valN_sum_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) :
    SExpr.evalF de fuel c (SExpr.sum "i" (SExpr.lit 3) (SExpr.var "i")) = ((3 : Nat) : ℂ) := by
  rw [valN_sum de fuel c "i" (SExpr.lit 3) (SExpr.var "i") 3 (fun k => k)
        (valN_lit _ _ _ _)
        (fun k _ => valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))]
  congr 1

/-! ### §8b′ ★★★★★ THE **Π** ARM — the twin `SExpr.prod` never had

⚠⚠ **`SExpr.prod` HAS EXISTED SINCE THE GRAMMAR WAS WRITTEN AND HAD NO VALUE LEMMA.**
`QParamExpr.lean:202` declares it, `evalF` folds it at `:412` — and §8b shipped `valN_sum` alone,
so every `Π`-`define` in the corpus was unreadable.  There are two, one per paper, and they are the
SAME formula: `GE2021.prog:ppSpec` and `Gidney2025.prog`'s power-product spec

    define ppSpec(k, a, S) = Π j < k . (1 - bit(S, j) + bit(S, j)*bit(a, j))

⇒ `powerProduct`'s `ensures` evaluated to whatever the missing arm left it as, and no row could
touch it.  Same defect class as `andN` having no chain (§8a″), one constructor over.

★ The proof is `valN_sum`'s with `+ ↦ *` and `0 ↦ 1`; the two folds differ only in their monoid,
which is why this is a copy of the STRUCTURE and not of an argument.

⚠ `hbo` IS BOUNDED BY `k < n` for the reason §8b records at length: an unbounded `hbo` is unmeetable
by any fuel-bounded body, i.e. by every recursive `define` in the corpus. -/

/-- the ℂ product-fold of a ℕ-valued body IS the ℕ fold, cast. -/
theorem foldl_mul_castC (bo : ℂ → ℂ) (g : Nat → Nat) :
    ∀ (L : List Nat), (∀ k ∈ L, bo ((k : Nat) : ℂ) = ((g k : Nat) : ℂ)) → ∀ (a : Nat),
      (L.map (fun x : Nat => ((x : Nat) : ℂ))).foldl (fun acc k => acc * bo k) ((a : Nat) : ℂ)
        = ((L.foldl (fun acc k => acc * g k) a : Nat) : ℂ) := by
  intro L
  induction L with
  | nil => intro _ a; rfl
  | cons k ks ih =>
      intro hg a
      show (ks.map _).foldl _ (((a : Nat) : ℂ) * bo ((k : Nat) : ℂ)) = _
      rw [hg k (by simp), ← Nat.cast_mul]
      exact ih (fun j hj => hg j (List.mem_cons_of_mem _ hj)) (a * g k)

/-- ★★★★★ **THE Π ARM.**  A `Π v < bd . bo` whose body means a natural number means the ℕ fold. -/
theorem valN_prod (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String) (bd bo : SExpr)
    (n : Nat) (g : Nat → Nat)
    (hbd : SExpr.evalF de fuel c bd = (n : ℂ))
    (hbo : ∀ k : Nat, k < n →
      SExpr.evalF de fuel (c.withVar v ((k : Nat) : ℂ)) bo = ((g k : Nat) : ℂ)) :
    SExpr.evalF de fuel c (SExpr.prod v bd bo)
      = (((List.range n).foldl (fun acc k => acc * g k) 1 : Nat) : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.prod v bd bo)
      = ((List.range (toN (SExpr.evalF de fuel c bd))).map (fun x : Nat => ((x : Nat) : ℂ))).foldl
          (fun acc (k : ℂ) => acc * SExpr.evalF de fuel (c.withVar v k) bo) 1 := by
    conv_lhs => rw [SExpr.evalF]
    simp [List.map_eq_flatMap]
  rw [hstep, valN_toN hbd]
  have h := foldl_mul_castC (fun z => SExpr.evalF de fuel (c.withVar v z) bo) g
    (List.range n) (fun k hk => hbo k (List.mem_range.mp hk)) 1
  simpa using h

/-- ⚠⚠ ANTI-VACUITY for §8b′: it COMPUTES, and at a body that is not constant — `Π j < 3 . (j+1)`
    is `6`.  A witness at `Π j < n . 1` would pass with the fold's monoid wrong. -/
theorem valN_prod_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) :
    SExpr.evalF de fuel c
        (SExpr.prod "i" (SExpr.lit 3) (SExpr.add (SExpr.var "i") (SExpr.lit 1)))
      = ((6 : Nat) : ℂ) := by
  rw [valN_prod de fuel c "i" (SExpr.lit 3) (SExpr.add (SExpr.var "i") (SExpr.lit 1)) 3
        (fun k => k + 1) (valN_lit _ _ _ _)
        (fun k _ => valN_add _ _ _ _ _ k 1
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])) (valN_lit _ _ _ _))]
  congr 1

/-- ★★★★★ **A `(-1)^…` SIGN, EVALUATED.**  ⚠ `valN_pow` cannot do this: its base has to be a
    NATURAL, and a sign's base is not.  `SExpr.pow` is a `zpow`, so the whole content is that a
    natural-valued exponent makes it an ordinary `pow` — which is what every sign row then reasons
    about with `pow_add` / `Even`.

    ★ Stated for `(-1)` alone rather than for a general base, because that is the only non-natural
    base the corpus's `ensures` scalars use, and a general statement would have to carry a
    `≠ 0` side condition no row can discharge from a parse. -/
theorem valN_pow_neg_one (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) (n : Nat)
    (he : SExpr.evalF de fuel c e = (n : ℂ)) :
    SExpr.evalF de fuel c ((SExpr.neg (SExpr.lit 1)).pow e) = (-1 : ℂ) ^ n := by
  simp only [SExpr.evalF, he, toI_cast]
  rw [zpow_natCast]
  norm_num

/-- ⚠⚠ ANTI-VACUITY, AND AT AN **ODD** EXPONENT.  A sign lemma checked only at an even exponent
    would be satisfied by the constant `1`; `Σ i < 3 . i` is `3`, and `(-1)³ = -1`. -/
theorem valN_pow_neg_one_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) :
    SExpr.evalF de fuel c
        ((SExpr.neg (SExpr.lit 1)).pow (SExpr.sum "i" (SExpr.lit 3) (SExpr.var "i")))
      = (-1 : ℂ) := by
  rw [valN_pow_neg_one de fuel c _ 3
    (valN_sum de fuel c "i" (SExpr.lit 3) (SExpr.var "i") 3 (fun k => k)
      (valN_lit _ _ _ _)
      (fun k _ => valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])))]
  norm_num

/-- ★ **THE `List.foldl` `valN_sum` HANDS BACK IS A `Finset.range` SUM.**

⚠ Needed because the two halves of the resource rail speak different dialects: `SExpr.evalF`'s
`.sum` arm is a `List.range` fold (`QParamExpr.lean:410`) while `Grover.cost_unrollAsc_sum` and
`Meaning.ResourceSumOver` state their answers as `∑ k ∈ Finset.range m`.  Without this bridge a
Σ-valued `resource` line cannot be compared with a varying-cell loop's cost at all. -/
theorem foldl_range_add_eq_sum (g : Nat → Nat) : ∀ m : Nat,
    (List.range m).foldl (fun acc k => acc + g k) 0 = ∑ k ∈ Finset.range m, g k := by
  intro m
  induction m with
  | zero => simp
  | succ p ih =>
      rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
      rfl

/-! ### §8b′ ★★★★★★ DRAPER'S BINARY-WEIGHT IDENTITY, INSIDE `SExpr.evalF`

⚠⚠ **`Σ_{i≥1} ⌊n/2ⁱ⌋ = n − w(n)`** — `log-adder.tex:137-138`, eq. `wn-eqn`.  A per-paper agent
proving Cain–Xu's QCLA columns named this as one of exactly two blockers: our circuits produce the
Σ (one carry-tree round per `i`), Draper's closed forms are stated in `w(n)` and `⌊log n⌋`, and
without the bridge NO Draper column can ever close.

★ **THE ARITHMETIC IS MATHLIB'S, AND IT WAS CHECKED BEFORE ANY INDUCTION WAS WRITTEN.**
`Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits` (`Mathlib/Data/Nat/Digits/Lemmas.lean:199`)
reads `(p − 1) * ∑ i ∈ range (log p n).succ, n / p ^ i.succ = n − (p.digits n).sum`; at `p = 2` the
left factor is `1` and the digit sum IS the popcount.  Nothing about ℕ is re-proved below.  What
IS built is the two things Mathlib cannot supply:

1. **the stationary-bound generalisation** — the paper's Σ runs to `⌊log n⌋`, but a `.prog` loop
   runs to whatever bound its own `for` says, so the identity is needed at ANY `b` with `n < 2ᵇ`;
2. **the transport into `evalF`** — the ⚠ hard half.  `SExpr.evalF` lands in ℂ and `toN` is
   `noncomputable` (`QParamExpr.lean:113`), so this can never be `#eval`'d; it is discharged
   SYMBOLICALLY through §8b's Σ arm, §8's `valN_shr`/`valN_add`/`valN_var`, and nothing else.

⚠⚠ **`w` IS NOT IN THE GRAMMAR AND CANNOT BE ADDED** (`never-add-spec-syntax-and-fix-defective-specs`).
`SExpr` has `sum`, `shr` and `ilog2` and no popcount, so a `.prog` `resource` line CANNOT be
written as `n - w(n)`: it must be written as the Σ.  ⇒ the deliverable is the CLOSED FORM OF THE Σ
ARM, and `binWeight` below exists to NAME that closed form on the Lean side so a Draper column can
be compared with the paper — it is not, and must not become, a spec-language leaf. -/

/-- `w(n)` — the binary weight (popcount), as the base-2 digit sum.  ⚠ LEAN-SIDE ONLY; see §8b′'s
    header for why this is deliberately not an `SExpr` leaf. -/
def binWeight (n : Nat) : Nat := (Nat.digits 2 n).sum

/-- `w(n) ≤ n`, so `n − w(n)` is honest under ℕ monus. -/
theorem binWeight_le (n : Nat) : binWeight n ≤ n := Nat.digit_sum_le 2 n

/-- ★★★★★★ **THE IDENTITY, AT ANY BOUND PAST WHICH THE TERMS VANISH.**

`∑_{i<b} ⌊n/2^(i+1)⌋ = n − w(n)` whenever `n < 2ᵇ`.  The bound is the loop's own trip count, not
`⌊log n⌋`: a carry tree over an `n`-bit register runs a fixed number of rounds and the identity has
to hold at THAT number.  Terms past `⌊log₂ n⌋` are `0`, which is the whole content added to
Mathlib's `log`-bounded form. -/
theorem sum_shr_eq_sub_binWeight (n b : Nat) (hb : n < 2 ^ b) :
    ∑ i ∈ Finset.range b, n / 2 ^ (i + 1) = n - binWeight n := by
  have key : ∑ i ∈ Finset.range (Nat.log 2 n + 1), n / 2 ^ (i + 1) = n - binWeight n := by
    have h := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := 2) n
    simpa [binWeight] using h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [binWeight]
  · have hlog : Nat.log 2 n + 1 ≤ b := Nat.log_lt_of_lt_pow hn.ne' hb
    rw [← key]
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hlog) ?_).symm
    intro i _ hni
    simp only [Finset.mem_range, not_lt] at hni
    exact Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- ★★★★★★ **THE Σ OF SHIFTS, IN CLOSED FORM, INSIDE `SExpr.evalF`** — the bridge itself.

A parsed line `Σ i < B . (N >> (i + 1))` — the ONLY way the grammar can express Draper's Σ — reads
as the natural number `n − w(n)`, provided the bound admits `n < 2^b`.

⚠ `hnE` is quantified over the binder value because `N` is read INSIDE the Σ's context; at the
overwhelmingly common `N = .var "n"` it is discharged by one `simp [Ctx.withVar, Ctx.lookupVar]`,
since `withVar` shadows `v` and not `n`. -/
theorem valN_sum_shr_succ (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String)
    (bd nE : SExpr) (n b : Nat)
    (hbd : SExpr.evalF de fuel c bd = (b : ℂ))
    (hnE : ∀ k : Nat, SExpr.evalF de fuel (c.withVar v ((k : Nat) : ℂ)) nE = (n : ℂ))
    (hb : n < 2 ^ b) :
    SExpr.evalF de fuel c (SExpr.sum v bd (SExpr.shr nE (SExpr.add (.var v) (.lit 1))))
      = ((n - binWeight n : Nat) : ℂ) := by
  rw [valN_sum de fuel c v bd (SExpr.shr nE (SExpr.add (.var v) (.lit 1))) b
        (fun k => n / 2 ^ (k + 1)) hbd
        (fun k _ => valN_shr de fuel _ _ _ n (k + 1) (hnE k)
          (valN_add de fuel _ _ _ k 1
            (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
            (valN_lit _ _ _ _))),
      foldl_range_add_eq_sum, sum_shr_eq_sub_binWeight n b hb]

/-- ★★★★★ …AND AT THE `toI` BOUNDARY, which is where `specCostOK` and `ResourceSumOver` read. -/
theorem toI_sum_shr_succ (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String)
    (bd nE : SExpr) (n b : Nat)
    (hbd : SExpr.evalF de fuel c bd = (b : ℂ))
    (hnE : ∀ k : Nat, SExpr.evalF de fuel (c.withVar v ((k : Nat) : ℂ)) nE = (n : ℂ))
    (hb : n < 2 ^ b) :
    toI (SExpr.evalF de fuel c (SExpr.sum v bd (SExpr.shr nE (SExpr.add (.var v) (.lit 1)))))
      = ((n - binWeight n : Nat) : ℤ) := by
  rw [valN_sum_shr_succ de fuel c v bd nE n b hbd hnE hb, toI_cast]

/-- ★★★★★★ **§8b MEETS THE LOOP RULE: A Σ LINE *IS* THE SUM OF ITS CELL LINES.**

⚠⚠ This is the equation `Meaning.ResourceSumOver` demands, and it is the ONLY thing standing
between a Σ-valued `resource` line and a `SpecCost.unrollAscSum` column.  Without it every lane
with a varying loop re-derives the Σ arm; with it, a lane supplies `hbo` (what one trip's line
reads to) and nothing else.

★ BODY-AGNOSTIC.  `bo` is arbitrary — the Draper carry tree's `N >> (v+1)` is one instance, and the
closed form of THAT instance is `toI_sum_shr_succ`.  ⚠ `hbo` is bounded by `k < b` for the reason
`valN_sum`'s docstring gives: an unbounded cell equation is unmeetable by a fuel-bounded body. -/
theorem toI_sum_eq_sum_toI_body (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String)
    (bd bo : SExpr) (b : Nat) (g : Nat → Nat)
    (hbd : SExpr.evalF de fuel c bd = (b : ℂ))
    (hbo : ∀ k : Nat, k < b →
      SExpr.evalF de fuel (c.withVar v ((k : Nat) : ℂ)) bo = ((g k : Nat) : ℂ)) :
    toI (SExpr.evalF de fuel c (SExpr.sum v bd bo))
      = ∑ i ∈ Finset.range b, toI (SExpr.evalF de fuel (c.withVar v ((i : Nat) : ℂ)) bo) := by
  rw [valN_sum de fuel c v bd bo b g hbd hbo, foldl_range_add_eq_sum, toI_cast, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i hi => by rw [hbo i (Finset.mem_range.mp hi), toI_cast])

/-- ★★★★★ **…AND THE SIDE CONDITION ITSELF, DISCHARGED.**  `hmem` is the lane's only input: the
    composite's line for key `k` is the Σ, and the cell's line for that key is the Σ's body.  Every
    other ingredient is §8b's.  The per-trip contexts are `c.withVar v i` — which is exactly what
    `elab_forRange` binds on the circuit side, so the two halves of the loop rule agree by
    construction rather than by a lane's choice of `cc`. -/
theorem resourceSumOver_of_sum_line (de : DefEnv) (c : Ctx) (v : String)
    {B1 B : SpecBlock} (bd bo : SExpr) (b : Nat) (g : Nat → Nat)
    (hbd : SExpr.evalF de 64 c bd = (b : ℂ))
    (hbo : ∀ k : Nat, k < b →
      SExpr.evalF de 64 (c.withVar v ((k : Nat) : ℂ)) bo = ((g k : Nat) : ℂ))
    (hmem : ∀ (k : ResKey) (e : SExpr), (k, e) ∈ B.resource →
      e = SExpr.sum v bd bo ∧ (k, bo) ∈ B1.resource) :
    Meaning.ResourceSumOver de 64 (fun i => c.withVar v ((i : Nat) : ℂ)) c b B1 B := by
  intro k e hm
  obtain ⟨rfl, hb1⟩ := hmem k e hm
  exact ⟨bo, hb1, toI_sum_eq_sum_toI_body de 64 c v bd bo b g hbd hbo⟩

/-- ⚠⚠ **ANTI-VACUITY AND CROSS-CHECK FOR §8b′, ON A NUMBER WHOSE THREE TERMS DIFFER.**

At `n = 11 = 1011₂`: `w(11) = 3` and `⌊11/2⌋ + ⌊11/4⌋ + ⌊11/8⌋ + ⌊11/16⌋ = 5 + 2 + 1 + 0 = 8
= 11 − 3`.  ★ The point of `11` rather than a power of two is that every term is DIFFERENT and the
closed form is not reachable by a degenerate reading. -/
theorem sum_shr_eq_sub_binWeight_at_eleven :
    ∑ i ∈ Finset.range 4, 11 / 2 ^ (i + 1) = 8 ∧ binWeight 11 = 3 ∧ (11 : Nat) - binWeight 11 = 8 :=
  ⟨by decide, by decide, by decide⟩

/-- ⚠ …and the EVALUATOR side is not vacuous either: the bridge fires on a real parsed shape. -/
theorem valN_sum_shr_succ_is_satisfiable (de : DefEnv) (fuel : Nat) :
    SExpr.evalF de fuel { (default : Ctx) with vars := [("n", ((11 : ℕ) : ℂ))] }
        (SExpr.sum "i" (SExpr.lit 4) (SExpr.shr (.var "n") (SExpr.add (.var "i") (.lit 1))))
      = ((8 : Nat) : ℂ) := by
  rw [valN_sum_shr_succ de fuel _ "i" (SExpr.lit 4) (.var "n") 11 4
        (valN_lit _ _ _ _)
        (fun k => by simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar])
        (by norm_num)]
  norm_num [binWeight]

/-! ### §8b″ ★★★★★★ **`w(n)` AS THE `.prog` ACTUALLY WRITES IT — AND THE THREE CARRY-TREE SUMS**

⚠⚠ §8b′ names the closed form `binWeight` on the LEAN side and says, correctly, that `w` is not a
grammar leaf.  What it did not supply is the bridge to the way a `.prog` is FORCED to write the
weight: `define wgt(n) = popCount(n, n)` over the corpus-wide `popCount` — i.e. `Σ i < n . bit(n,i)`
— because that is the only popcount the grammar has.  `Audit/CainXu2026/ResourceProof.lean` §13
already transports `popCount(X,N)` through `evalF`; what was missing, and is supplied here, is that
**`popCount n n` and `binWeight n` are the same natural number**, so a Draper line written in
`wgt(n)` and a Σ-of-shifts produced by a loop meet.

★ AND THE THREE SUMS THE CARRY TREE ACTUALLY PRODUCES.  Draper's reversible carry-status circuit
(`log-adder.tex:370/379/389`) is three round families whose trip counts are
`⌊n/2ˢ⌋ − 1`, `⌊n/2ˢ⌋` and `⌈⌊n/2ˢ⌋/2⌉ − 1`; the closed forms are `n − w(n) − ⌊log n⌋`,
`n − w(n)` and `n − ⌊log n⌋ − 1`.  All three are stated ADDITIVELY below — `A + w(n) + lg = n`
rather than `A = n − w(n) − lg` — because ℕ monus is not what a `resource` line means: the line is
read through `toI` into ℤ, and the additive form is the one that `push_cast` can move across that
boundary without a side condition.  ⚠ That choice is load-bearing, not cosmetic.

⚠ THE HYPOTHESIS IS ALWAYS `2^lg ≤ n < 2·2^lg`, which is exactly the `requires` every QCLA gadget
in `CainXu2026.prog` carries, and it PINS `lg = ⌊log₂ n⌋` (`log_eq_of_pow_le` below).  Nothing
here needs a caller-supplied log to be honest. -/

/-- `Σ_{k<b} [bit k of s] = w(s)` once `b` is past the top set bit.  ⚠ The induction peels at the
    BOTTOM (`Finset.sum_range_succ'`) because `Nat.digits` recurses on `s / 2`, not on `s`'s top
    bit; a tail peel cannot take the step. -/
theorem sumbits_eq_binWeight : ∀ (b s : Nat), s < 2 ^ b →
    (∑ k ∈ Finset.range b, (if s.testBit k then 1 else 0)) = binWeight s := by
  intro b
  induction b with
  | zero => intro s hs; interval_cases s; simp [binWeight]
  | succ m ih =>
      intro s hs
      rw [Finset.sum_range_succ']
      have hd : s / 2 < 2 ^ m := by rw [pow_succ] at hs; omega
      simp only [fun k => Nat.testBit_succ s k]
      rw [ih (s / 2) hd]
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simp [binWeight]
      · have hb0 : (if s.testBit 0 then 1 else 0) = s % 2 := by
          rcases Nat.even_or_odd s with he | ho
          · simp [Nat.testBit_zero, Nat.even_iff.mp he]
          · simp [Nat.testBit_zero, Nat.odd_iff.mp ho]
        have hbw : binWeight s = s % 2 + binWeight (s / 2) := by
          conv_lhs => rw [binWeight, Nat.digits_def' (by norm_num : (1 : Nat) < 2) hs0]
          simp [binWeight]
        rw [hb0, hbw]; omega

/-- ★ `Σ_{k<m} [bit k of s]` IS the corpus `popCount` — the `Finset` form `evalF` hands back.
    ⚠ NAMED APART from `ResourceProof.sum_range_testBit_eq_popCount`, which is the same fact in an
    audit file's own namespace; this is the rail's copy and the audit file may drop its own. -/
theorem sum_testBit_eq_popCount (s : Nat) : ∀ m,
    (∑ k ∈ Finset.range m, (if s.testBit k then 1 else 0)) = popCount s m := by
  intro m
  induction m with
  | zero => simp [popCount]
  | succ p ih => rw [Finset.sum_range_succ, ih, popCount_succ]

/-- ★★★★★★ **THE BRIDGE: the corpus `popCount` IS `binWeight`** whenever the window is past the
    top set bit. -/
theorem popCount_eq_binWeight (s b : Nat) (h : s < 2 ^ b) : popCount s b = binWeight s := by
  rw [← sum_testBit_eq_popCount, sumbits_eq_binWeight b s h]

/-- ★★★★★★ **…AND AT THE `.prog`'s OWN WINDOW.**  `define wgt(n) = popCount(n, n)`: every set bit
    of `n` sits strictly below index `n`, so the corpus definition is Draper's `w` exactly. -/
theorem wgt_eq_binWeight (n : Nat) : popCount n n = binWeight n :=
  popCount_eq_binWeight n n Nat.lt_two_pow_self

/-- ★★★★★ **THE ADDITIVE FORM OF §8b′'s IDENTITY, AT THE BOUND A LOOP ACTUALLY RUNS TO.**
    `n < 2^(b+1)` — one weaker than `sum_shr_eq_sub_binWeight`'s — because a carry tree over an
    `n`-bit register runs `⌊log n⌋` rounds, not `⌊log n⌋ + 1`, and the last term is already `0`. -/
theorem sum_shr_add_binWeight (n b : Nat) (hb : n < 2 ^ (b + 1)) :
    (∑ i ∈ Finset.range b, n / 2 ^ (i + 1)) + binWeight n = n := by
  have h := sum_shr_eq_sub_binWeight n (b + 1) hb
  rw [Finset.sum_range_succ, Nat.div_eq_of_lt hb] at h
  have := binWeight_le n
  omega

/-- ⚠ `2^lg ≤ n < 2·2^lg` PINS the log — so a gadget's `lg` parameter is not a second, independent
    quantity and `ilog2 n` may be rewritten to it. -/
theorem log_eq_of_pow_le (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    Nat.log 2 n = lg :=
  Nat.log_eq_of_pow_le_of_lt_pow hlo (by rw [pow_succ]; omega)

/-- ★ `Σ (f k − 1) + m = Σ f k` on a family with no empty cell — the ℕ-monus-free way to say that
    a round family's trip count is "one fewer than the shift".  ⚠ Stated additively for the reason
    §8b″'s header gives. -/
theorem sum_sub_one (f : Nat → Nat) : ∀ m, (∀ k, k < m → 1 ≤ f k) →
    (∑ k ∈ Finset.range m, (f k - 1)) + m = ∑ k ∈ Finset.range m, f k := by
  intro m
  induction m with
  | zero => simp
  | succ p ih =>
      intro h
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih (fun k hk => h k (by omega))]
      have := h p (by omega)
      omega

/-- ★ `⌈⌊n/2ᵏ⌋/2⌉ = ⌊n/2^(k+1)⌋ + [bit k of n]` — the C-round trip count, split into the part the
    weight identity eats and the part the popcount does.  ⚠ `(m+1)/2` is a CEILING written the way
    the `.prog` must write it (the grammar has `//` and no `⌈⌉`). -/
theorem half_succ_shr (n k : Nat) :
    (n / 2 ^ k + 1) / 2 = n / 2 ^ (k + 1) + (if n.testBit k then 1 else 0) := by
  have hdd : n / 2 ^ k / 2 = n / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hb : (if n.testBit k then (1 : Nat) else 0) = n / 2 ^ k % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : n / 2 ^ k % 2 = 1
    · simp [h]
    · have h0 : n / 2 ^ k % 2 = 0 := by omega
      simp [h0]
  rw [hb, ← hdd]; omega

/-- ★ the popcount BELOW the top bit is `w(n) − 1`: bit `lg` is set and nothing above it is. -/
theorem popCount_below_top (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    popCount n lg + 1 = binWeight n := by
  have h1 : popCount n (lg + 1) = binWeight n :=
    popCount_eq_binWeight n (lg + 1) (by rw [pow_succ]; omega)
  have hbit : n.testBit lg = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,
        show n / 2 ^ lg = 1 from Nat.div_eq_of_lt_le (by simpa using hlo) (by omega)]
    simp
  rw [popCount_succ, hbit] at h1
  simpa using h1

/-- ★★★★★★ **DRAPER'S P-ROUNDS SUM** — `log-adder.tex:370`, *"The total number of gates is thus
    n − w(n) − ⌊log n⌋."*  The circuit runs levels `s = 1 … lg−1`, level `s` contributing
    `⌊n/2ˢ⌋ − 1` Toffolis. -/
theorem draperPSum (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    (∑ k ∈ Finset.range (lg - 1), (n / 2 ^ (k + 1) - 1)) + binWeight n + lg = n := by
  cases lg with
  | zero =>
      simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.zero_add]
      simp only [pow_zero] at hlo hhi
      interval_cases n
      simp [binWeight]
  | succ m =>
      have hcell : ∀ k, k < m → 1 ≤ n / 2 ^ (k + 1) := fun k hk =>
        (Nat.one_le_div_iff (Nat.two_pow_pos _)).mpr
          (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlo)
      have hs := sum_sub_one (fun k => n / 2 ^ (k + 1)) m hcell
      simp only [Nat.add_sub_cancel] at hs ⊢
      have htot := sum_shr_add_binWeight n (m + 1) (by rw [pow_succ]; omega)
      rw [Finset.sum_range_succ,
          show n / 2 ^ (m + 1) = 1 from
            Nat.div_eq_of_lt_le (by simpa using hlo) (by rw [pow_succ] at hhi ⊢; omega)] at htot
      omega

/-- ★★★★★★ **DRAPER'S G-ROUNDS SUM** — `log-adder.tex:379`, *"The total number of gates is
    n − w(n)."*  Levels `s = 1 … lg`, level `s` contributing `⌊n/2ˢ⌋`. -/
theorem draperGSum (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    (∑ k ∈ Finset.range lg, n / 2 ^ (k + 1)) + binWeight n = n :=
  sum_shr_add_binWeight n lg (by rw [pow_succ]; omega)

/-- ★★★★★★ **DRAPER'S C-ROUNDS SUM** — `log-adder.tex:389`, *"The total number of gates is
    n − ⌊log n⌋ − 1."*  ⚠ THE WEIGHT CANCELS: the shift half contributes `n − w(n)` and the
    ceiling half contributes `w(n) − 1`, so this round family alone is weight-free.  That
    cancellation is why the composite `4n − 3w(n) − 3⌊log n⌋ − 1` has a `3` and not a `4`. -/
theorem draperCSum (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    (∑ k ∈ Finset.range lg, ((n / 2 ^ k + 1) / 2 - 1)) + lg + 1 = n := by
  have hcell : ∀ k, k < lg → 1 ≤ (n / 2 ^ k + 1) / 2 := by
    intro k hk
    have h2 : 2 ≤ n / 2 ^ k :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr
        (by calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
              _ ≤ 2 ^ lg := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ ≤ n := hlo)
    omega
  have hs := sum_sub_one (fun k => (n / 2 ^ k + 1) / 2) lg hcell
  simp only at hs
  have hsplit : (∑ k ∈ Finset.range lg, ((n / 2 ^ k + 1) / 2))
      = (∑ k ∈ Finset.range lg, n / 2 ^ (k + 1))
        + (∑ k ∈ Finset.range lg, (if n.testBit k then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => half_succ_shr n k)
  rw [sum_testBit_eq_popCount] at hsplit
  have hg := draperGSum n lg hlo hhi
  have hp := popCount_below_top n lg hlo hhi
  omega

/-- ⚠⚠ **ANTI-VACUITY FOR §8b″, AT A WIDTH WHERE ALL THREE FAMILIES DIFFER.**  `n = 11`,
    `lg = 3` (`8 ≤ 11 < 16`): `w = 3`, so P `= 11 − 3 − 3 = 5`, G `= 11 − 3 = 8`,
    C `= 11 − 3 − 1 = 7`, and the composite `2·5 + 8 + 7 = 25 = 4·11 − 3·3 − 3·3 − 1`.
    ★ Every one of the three is a different number, and the `wgt`/`binWeight` bridge is exercised
    on the same width. -/
theorem draperSums_at_eleven :
    (∑ k ∈ Finset.range 2, (11 / 2 ^ (k + 1) - 1)) = 5
    ∧ (∑ k ∈ Finset.range 3, 11 / 2 ^ (k + 1)) = 8
    ∧ (∑ k ∈ Finset.range 3, ((11 / 2 ^ k + 1) / 2 - 1)) = 7
    ∧ popCount 11 11 = 3 ∧ binWeight 11 = 3
    ∧ 2 * 5 + 8 + 7 = 4 * 11 - 3 * 3 - 3 * 3 - 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠ …and the three closed forms really are what §8b″ claims at that point, THROUGH the additive
    statements rather than by re-deciding them. -/
theorem draperSums_at_eleven_via_the_theorems :
    (∑ k ∈ Finset.range (3 - 1), (11 / 2 ^ (k + 1) - 1)) + binWeight 11 + 3 = 11
    ∧ (∑ k ∈ Finset.range 3, 11 / 2 ^ (k + 1)) + binWeight 11 = 11
    ∧ (∑ k ∈ Finset.range 3, ((11 / 2 ^ k + 1) / 2 - 1)) + 3 + 1 = 11 :=
  ⟨draperPSum 11 3 (by norm_num) (by norm_num),
   draperGSum 11 3 (by norm_num) (by norm_num),
   draperCSum 11 3 (by norm_num) (by norm_num)⟩

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS for §8** (`unsatisfiable-hypothesis-passes-every-gate`).
    `valN_iteCmp_eq` is the only rule here with IMPLICATION hypotheses, and a rule whose two branch
    obligations could never both be met would prove nothing and still go green.  This is a real
    instance with both discharged. -/
theorem valN_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) :
    SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.eq (.lit 1) (.lit 1) (.lit 7) (.lit 7))
      = ((7 : Nat) : ℂ) :=
  valN_iteCmp_eq de fuel c _ _ _ _ 1 1 7 (valN_lit _ _ _ _) (valN_lit _ _ _ _)
    (fun _ => valN_lit _ _ _ _) (fun _ => valN_lit _ _ _ _)

/-! ### §8c ★★★★★★ **THE ARRAY-Σ BRIDGE** — a `Σ` whose cell reads a TABLE, over ANY `DefEnv`

⚠⚠ **THE PREMISE THIS SECTION WAS BUILT ON WAS ALREADY FALSE, AND THAT IS THE FINDING.**  Three
separate handoffs carried *"`ge2021Unlookup`, `maskedPhaseFlips` and `cliffQROM`'s entries evaluate a
`Σ` over an ARRAY read (`T`/`Tbar`), which needs the `.idx` arm of `evalF_sum_nat` bridged to
`GPred.testBit` on the circuit side — a real gap, not effort."*  **THERE IS NO SUCH GAP AND THERE
NEVER WAS.**  `evalF_idx_any` (`QParamEval` §1), `bit_value_gen` (§8a) and `valN_sum` (§8b) already
compose to exactly that bridge, and `Arithmetic/Corpus/CorpusArithResourceBabbushQROM.lean:149`
already spends the composition on a real `T` read.  What was missing was not a RULE but a NAME: the
composition had to be re-derived by hand, at a hard-wired `Ctx`, in every lane that wanted it
(`GidneyEkera2021/ResourceProof.lean` §13 and §15a are two such derivations, ~60 lines each).

★ **THIS SECTION IS THE NAME.**  It adds no mathematics — every step below is a `rw` through §8a/§8b
— and it is stated `DefEnv`-general AND `Ctx`-general so a lane supplies only (a) its table and
(b) its row index, exactly as §0 of `CorpusArithResourceSmall` does for `popc`.

⚠⚠ **`ArrEnv` AND `Ctx.arrs` ARE DIFFERENT OBJECTS AND THIS SECTION DOES NOT CONFLATE THEM.**  The
CIRCUIT reads a table through `ArrEnv = List (String × (ℕ → ℕ))` and branches on `GPred.testBit`;
the SPEC reads it through `Ctx.arrs = List (String × (ℕ → ℂ))` and sums `bit(e,k)` in ℂ.  Everything
below is on the **SPEC** side only.  `harr` is the single place the lane's `tb : ℕ → ℕ` enters here,
and a column is the claim that the SAME `tb` also satisfies the circuit's `aenv.find?` hypothesis —
two obligations, deliberately not one.

⚠⚠ **`harr` IS LOAD-BEARING AND ITS ABSENCE IS SILENT.**  `Binding.ctxOf` builds `vars` only, so
`Ctx.arrs = []` and `lookupArr` returns the constant `0`.  A column proved in that context reads
every `A[…]` as `0`, collapses the `Σ`, and asserts a SMALLER, FALSE number that no build flags.
`arrRowPop_is_not_table_blind` below is the check that this cannot pass unnoticed.

⚠ **THE FUEL GROWS BY ONE, NOT TWO.**  `.sum` is fuel-transparent (only `.app` consumes), so the
single `bit` application is the whole cost — unlike §0's `popc`, which pays a second unit for its
own `.app`. -/

/-- one row of a table, popcounted over a window — the ℕ-side name for what §8c's `Σ` reads to. -/
def arrRowPop (tb : Nat → Nat) (row w : Nat) : Nat :=
  ∑ k ∈ Finset.range w, bitN (tb row) k

/-- ★ **A TABLE SURVIVES EVERY BINDER A `Σ` INTRODUCES.**  `withVar` touches `vars` only, so the
    `arrs` field — and hence `lookupArr` — is untouched.  Needed because §8c's `harr` is stated at
    the OUTER context and spent under the binder. -/
@[simp] theorem lookupArr_withVar (c : Ctx) (v : String) (x : ℂ) (nm : String) :
    (c.withVar v x).lookupArr nm = c.lookupArr nm := rfl

/-- ★★★★★★ **`Σ v < B . bit(A[ie], v)` IS THE POPCOUNT OF ROW `ie`**, over ANY `DefEnv` declaring
`bit` and ANY `Ctx` carrying the table.

⚠ `hie` is the clause that does the real work: it demands the index expression `ie` read to the
SAME row `row` at every trip — i.e. that `ie` does NOT depend on the binder `v`.  A `Σ` whose array
index moves with its own binder is a DIFFERENT quantity (a diagonal, not a row) and this rule must
not close it; `valN_sum_bit_idx_refuses_a_moving_index` is that negative control, and it fails on
`hie` specifically rather than on any syntactic mismatch. -/
theorem valN_sum_bit_idx (de : DefEnv)
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (v arr : String) (bd ie : SExpr) (n row : Nat) (tb : Nat → Nat)
    (hbd : SExpr.evalF de (F+1) c bd = (n : ℂ))
    (harr : ∀ j, c.lookupArr arr j = ((tb j : Nat) : ℂ))
    (hie : ∀ k : Nat, k < n →
      toN (SExpr.evalF de F (c.withVar v ((k : Nat) : ℂ)) ie) = row) :
    SExpr.evalF de (F+1) c (SExpr.sum v bd (SExpr.app "bit" [SExpr.idx arr ie, .var v]))
      = ((arrRowPop tb row n : Nat) : ℂ) := by
  rw [valN_sum de (F+1) c v bd _ n (fun k => bitN (tb row) k) hbd
        (fun k hk => bit_value_gen de hlkB F (c.withVar v ((k : Nat) : ℂ))
          (SExpr.idx arr ie) (.var v) (tb row) k
          (by rw [evalF_idx_any, hie k hk]; exact harr row)
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))),
      foldl_range_add_eq_sum]
  rfl

/-- ★★★★★★ **THE DOUBLE ARRAY-Σ** — `Σ vO < BO . (Σ vI < BI . bit(A[ie], vI))`, the shape a
WINDOWED table lookup's `clifford` line actually has (`czMasked`, `cliffQROM`).

★ The inner index `ie` may depend on the OUTER binder — that is the point: `rowf m` is the row trip
`m` reads.  It may NOT depend on the inner binder, for the reason `valN_sum_bit_idx` gives. -/
theorem valN_sum_sum_bit_idx (de : DefEnv)
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (vO vI arr : String) (bdO bdI ie : SExpr)
    (nO nI : Nat) (rowf : Nat → Nat) (tb : Nat → Nat)
    (hbdO : SExpr.evalF de (F+1) c bdO = (nO : ℂ))
    (hbdI : ∀ m : Nat, m < nO →
      SExpr.evalF de (F+1) (c.withVar vO ((m : Nat) : ℂ)) bdI = (nI : ℂ))
    (harr : ∀ j, c.lookupArr arr j = ((tb j : Nat) : ℂ))
    (hie : ∀ m : Nat, m < nO → ∀ k : Nat, k < nI →
      toN (SExpr.evalF de F ((c.withVar vO ((m : Nat) : ℂ)).withVar vI ((k : Nat) : ℂ)) ie)
        = rowf m) :
    SExpr.evalF de (F+1) c
        (SExpr.sum vO bdO (SExpr.sum vI bdI (SExpr.app "bit" [SExpr.idx arr ie, .var vI])))
      = (((∑ m ∈ Finset.range nO, arrRowPop tb (rowf m) nI : Nat)) : ℂ) := by
  rw [valN_sum de (F+1) c vO bdO _ nO (fun m => arrRowPop tb (rowf m) nI) hbdO
        (fun m hm => valN_sum_bit_idx de hlkB F (c.withVar vO ((m : Nat) : ℂ)) vI arr bdI ie
          nI (rowf m) tb (hbdI m hm) (fun j => harr j) (fun k hk => hie m hm k hk)),
      foldl_range_add_eq_sum]

/-! #### §8c′ ⚠ THE SANITY CHECKS AND THE NEGATIVE CONTROLS

⚠⚠ Two controls in this campaign were "refused" for a SYNTAX error, never reached the clause under
test, and printed green anyway.  Each control below therefore asserts **which** clause fired. -/

/-- the probe table: row `0` is `7 = 111₂`, every other row is empty.  ★ Chosen so the DIAGONAL read
    (`1`) equals NO row's popcount (`3`, `0`, `0`) — a bit-symmetric or constant table would let the
    negative control pass by coincidence. -/
def nqProbe : Nat → Nat := fun j => if j = 0 then 7 else 0

/-- ⚠ SANITY, AT THREE CONCRETE WIDTHS.  `arrRowPop` counts the window, not the whole row: row `0`
    of `nqProbe` has three set bits, so widths `1`/`2`/`3` read `1`/`2`/`3`. -/
theorem arrRowPop_at_three_widths :
    arrRowPop nqProbe 0 1 = 1 ∧ arrRowPop nqProbe 0 2 = 2 ∧ arrRowPop nqProbe 0 3 = 3 :=
  ⟨by decide, by decide, by decide⟩

/-- ⚠⚠ **NEGATIVE CONTROL 1 — THE TABLE-BLIND READING IS A DIFFERENT NUMBER.**  This is the
    `ctxOf`-alone defect §8c's header warns about, made numeric: had `harr` been dischargeable
    against an empty `Ctx.arrs`, the column would assert `0` where the truth is `3`. -/
theorem arrRowPop_is_not_table_blind :
    arrRowPop (fun _ => 0) 0 3 = 0 ∧ arrRowPop nqProbe 0 3 = 3
      ∧ arrRowPop (fun _ => 0) 0 3 ≠ arrRowPop nqProbe 0 3 :=
  ⟨by decide, by decide, by decide⟩

/-- ⚠⚠ **NEGATIVE CONTROL 2a — A MOVING INDEX IS NOT ANY ROW.**  The diagonal
    `Σ k < 3 . bit(A[k], k)` reads `1` on `nqProbe`, and `1` is not the popcount of ANY row in the
    window.  So `valN_sum_bit_idx`'s CONCLUSION is false for every `row` here — the rule had better
    be inapplicable, and 2b says exactly which hypothesis makes it so. -/
theorem diagonal_is_no_row_of_nqProbe :
    (∑ k ∈ Finset.range 3, bitN (nqProbe k) k) = 1
      ∧ ∀ row, row < 3 → (∑ k ∈ Finset.range 3, bitN (nqProbe k) k) ≠ arrRowPop nqProbe row 3 := by
  refine ⟨by decide, ?_⟩
  intro row hrow
  interval_cases row <;> decide

/-- ⚠⚠ **NEGATIVE CONTROL 2b — AND THE CLAUSE THAT FIRES IS `hie`.**  For the moving index
    `ie = .var v` there is NO `row` satisfying `valN_sum_bit_idx`'s `hie`, so the rule cannot be
    applied at all.  ★ This is the assertion that the refusal is on the clause under test and not on
    a syntactic mismatch: the statement below IS `hie`, instantiated, and it is refuted. -/
theorem valN_sum_bit_idx_refuses_a_moving_index (de : DefEnv) (F : Nat) (c : Ctx) (v : String) :
    ¬ ∃ row : Nat, ∀ k : Nat, k < 3 →
        toN (SExpr.evalF de F (c.withVar v ((k : Nat) : ℂ)) (SExpr.var v)) = row := by
  rintro ⟨row, h⟩
  have e : ∀ k : Nat, toN (SExpr.evalF de F (c.withVar v ((k : Nat) : ℂ)) (SExpr.var v)) = k := by
    intro k
    rw [valN_var de F _ v k (by simp [Ctx.withVar, Ctx.lookupVar])]
    exact toN_cast k
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num)
  rw [e 0] at h0; rw [e 1] at h1
  omega

/-- ⚠ ANTI-VACUITY — §8c FIRES ON A REAL PARSED SHAPE and returns the RIGHT number (`3`, not `0`).
    A rule no instance can meet proves nothing. -/
theorem valN_sum_bit_idx_is_satisfiable (de : DefEnv)
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) :
    SExpr.evalF de (F+1)
        { (default : Ctx) with arrs := [("A", fun j => ((nqProbe j : Nat) : ℂ))] }
        (SExpr.sum "m" (SExpr.lit 3) (SExpr.app "bit" [SExpr.idx "A" (SExpr.lit 0), .var "m"]))
      = ((3 : Nat) : ℂ) := by
  rw [valN_sum_bit_idx de hlkB F _ "m" "A" (SExpr.lit 3) (SExpr.lit 0) 3 0 nqProbe
        (valN_lit _ _ _ _)
        (fun j => by simp [Ctx.lookupArr])
        (fun k _ => by rw [valN_lit de F _ 0]; exact toN_cast 0)]
  rw [show arrRowPop nqProbe 0 3 = 3 from by decide]

/-! ## §9 ★★★★★★ THE CONTIGUOUS BAND, READ BY INDEX

⚠ §6 gives the AGREEMENT machinery for an arbitrary list of writes, which is what a STRIDED band
needs.  The overwhelmingly common shape in the corpus is simpler and was still missing: a
contiguous `q[0, E)`, where wire `w` holds bit `w` and nothing else is touched.

★ `gidneyFirst` could enumerate its five wires by hand.  NOTHING PARAMETRIC CAN — `gidneyInterior`'s
band is `q[0, 3*i+5)` and its wires are `3*i-1 … 3*i+4`.  These two rules are what make a
parametric row cost the same as a literal one, and they are stated on `List.range` so that
`Band.wires` reduces to them once, here, rather than in every lane. -/

/-- ★★★★★ **READING A WIRE OUT OF A CONTIGUOUS BAND WRITE.**  `q[0, n)` puts bit `w` of the value
    at wire `w`, and leaves every wire at or above `n` exactly as it found it. -/
theorem writeBits_range (v : Nat) : ∀ (n : Nat) (f : BasisFn) (w : Nat),
    writeBits (List.range n) v f w = if w < n then Nat.testBit v w else f w := by
  intro n
  induction n with
  | zero => intro f w; simp [writeBits]
  | succ m ih =>
      intro f w
      have hz : (List.range (m+1)).zipIdx = (List.range m).zipIdx ++ [(m, m)] := by
        rw [List.range_succ, List.zipIdx_append]
        simp
      simp only [writeBits, hz, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hw : w = m
      · subst hw; simp [setAt]
      · have hb : (w == m) = false := by simp [hw]
        simp only [setAt, hb, Bool.false_eq_true, if_false]
        have hprev := ih f w
        simp only [writeBits] at hprev
        rw [hprev]
        by_cases h2 : w < m
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]

/-- ★★★★ …and a contiguous `q[0, E)` names exactly `List.range n`, whatever `E` evaluates to. -/
theorem wires_range_zero (de : DefEnv) (F : Nat) (c : Ctx) (E : SExpr) (n : Nat)
    (hE : SExpr.evalF de F c E = (n : ℂ)) :
    Band.wires de F c (Band.range Space.q (SExpr.lit 0) E) = List.range n := by
  have h0 : toN (SExpr.evalF de F c (SExpr.lit 0)) = 0 := valN_toN (valN_lit _ _ _ _)
  have hn : toN (SExpr.evalF de F c E) = n := valN_toN hE
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires, h0, hn, hsp, Bool.false_eq_true, if_false]
  simp

/-- ★★★★★★ the two together, in the form a row consumes: the assignment `|e⟩_q[0, E)` prepares. -/
theorem basisOf_range_eval (de : DefEnv) (F : Nat) (c : Ctx) (E e : SExpr) (n v w : Nat)
    (hE : SExpr.evalF de F c E = (n : ℂ)) (he : SExpr.evalF de F c e = (v : ℂ)) :
    basisOf de F c (Writer.ketE e (Band.range Space.q (SExpr.lit 0) E)) (fun _ => false) w
      = if w < n then Nat.testBit v w else false := by
  simp only [basisOf, wires_range_zero de F c E n hE, valN_toN he]
  exact writeBits_range v n _ w

/-- ⚠⚠ ANTI-VACUITY for §9: `hE`/`he` are INHABITED, and the rule then computes the assignment one
    expects — bit 0 of `5` written across `q[0,3)` is `1`. -/
theorem basisOf_range_is_satisfiable (de : DefEnv) (F : Nat) (c : Ctx) :
    basisOf de F c (Writer.ketE (SExpr.lit 5) (Band.range Space.q (SExpr.lit 0) (SExpr.lit 3)))
        (fun _ => false) 0 = true := by
  rw [basisOf_range_eval de F c (SExpr.lit 3) (SExpr.lit 5) 3 5 0
        (valN_lit _ _ _ _) (valN_lit _ _ _ _)]
  decide

/-! ### §9b the ensures CELLS of a contiguous band — the parametric counterpart of a `rcases` -/

/-- ★★★★★ `gidneyFirst` could `rcases` its five ensures cells.  A band of width `3*i+5` has no
    finite case list, so the cells are characterised by MEMBERSHIP instead: every cell of
    `|e⟩_q[0, E)` is `(w, bit w of e)` for some `w < n`. -/
theorem writerCells_range_mem (de : DefEnv) (F : Nat) (c : Ctx) (E e : SExpr) (n v : Nat)
    (hE : SExpr.evalF de F c E = (n : ℂ)) (he : SExpr.evalF de F c e = (v : ℂ)) :
    ∀ p ∈ writerCells de F c (Writer.ketE e (Band.range Space.q (SExpr.lit 0) E)),
      p.1 < n ∧ p.2 = Nat.testBit v p.1 := by
  intro p hp
  simp only [writerCells, wires_range_zero de F c E n hE, valN_toN he,
             List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [List.length_range, Nat.zero_add] at hlt
  simp only [List.getElem_range, Nat.sub_zero] at hget
  exact ⟨by omega, by simp [hget]⟩

/-! ### §9c ★★★★★★ WRITING ONE WIRE OF A CONTIGUOUS BAND — what a straight-line row open-coded

⚠ `gidneyFirst`, `gidneyInterior` and `gidneyLast` each end with a `funext k` and a case split
proving "the update chain equals the band write of the arithmetic value".  All three are instances
of ONE fact: a band write is determined by the BITS of the value it writes, so updating wire `t` to
`w`'s bit `t` turns the band write of `v` into the band write of `w` — provided `v` and `w` agree
off `t`.  That side condition is exactly what a `testBit_*` lemma supplies, and it is the whole
content of those three case splits.

★ It also says why the band cannot be dropped: OUTSIDE the band both sides are `false`, so a cell
whose target escaped `W` would break the equality on a wire nothing writes. -/

/-- ★★★★★★ **ONE UPDATE ON A CONTIGUOUS BAND.**  If `w` agrees with `v` on every bit but `t`, then
    writing `w`'s bit `t` onto `v`'s band write yields `w`'s band write. -/
theorem update_writeBits_range (W t v w : Nat) (ht : t < W)
    (hO : ∀ j, j ≠ t → Nat.testBit w j = Nat.testBit v j) :
    update (writeBits (List.range W) v (fun _ => false)) t (Nat.testBit w t)
      = writeBits (List.range W) w (fun _ => false) := by
  funext k
  by_cases hk : k = t
  · subst hk; simp [update, writeBits_range, ht]
  · simp only [update, if_neg hk, writeBits_range]
    by_cases hlt : k < W
    · rw [if_pos hlt, if_pos hlt]; exact (hO k hk).symm
    · rw [if_neg hlt, if_neg hlt]

/-- ⚠⚠ ANTI-VACUITY for §9c: `hO` is INHABITED at a value that really does differ in one bit —
    `0` and `1` agree everywhere but bit `0` — and the rule then computes.
    ★ The load-bearing discharge is at the INTENDED CALLER, which is what actually detects a
    vacuous hypothesis (`unsatisfiable-hypothesis-passes-every-gate`): `CorpusMeasAdder` §4c's
    `cxAct_band` / `ccxAct_band` meet `hO` from `testBit_cxNat` / `testBit_ccxNat`. -/
theorem update_writeBits_range_is_satisfiable (W : Nat) (hW : 0 < W) :
    update (writeBits (List.range W) 0 (fun _ => false)) 0 (Nat.testBit 1 0)
      = writeBits (List.range W) 1 (fun _ => false) :=
  update_writeBits_range W 0 0 1 hW (by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
    simp [Nat.testBit_succ])


/-! ### §9d ★★★★★★ **THE SECOND DRIVER** — the corpus's dominant row shape, in ONE theorem

⚠ Measured over the four rows written on 2026-08-22/23 (`gidneyFirst`, `gidneyInterior`,
`gidneyLast`, `finalCxCascade`, `gidneyForwardProp`, `gidneyForward`): **~45 of ~60 lines per row
were IDENTICAL** — `rw [X_binders]; intro`, the `withVar` lookups, `writerCells_range_mem` + `omega`
for the ensures conjunct, and the `basisOf` / `wires_range_zero` rewrite for the assumes.  Only the
band's value, the `define`'s value and the CHANNEL's action differ.

★ `specTriple_of_basis_relabel` (§4) removed the MATRIX boilerplate.  This removes the BINDER and
BAND boilerplate on top of it, for the shape

      ∀ x < bd .  assumes |x⟩_q[0, E)   ensures |V⟩_q[0, E)

which is every contiguous-band basis row in `MeasAdder` and the shape `GE2021` /
`Gidney2025` use throughout.  A row is then THREE facts and nothing else:
`E` means `W`, `V` means `vNat j`, and the channel carries the band write of `j` to that of
`vNat j`.

⚠ SCOPE, stated so it cannot become the next green-and-dead claim: ONE binder, assumes writer
exactly `|x⟩_q[0, E)`.  `Shor` and `Grover` do NOT fit — their writers are TENSORS of
`.one`/STRIDED bands at a non-zero base, and they need the tensor + stride counterparts of §9.
That is the next mechanisation step, not a defect of this one. -/

/-- ★★★★★★ **A CONTIGUOUS-BAND BASIS ROW IS THREE FACTS.**  Give the band's width, the `ensures`
    value, and the channel's action on a band write; everything else is discharged here. -/
theorem specTriple_of_range_row
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (xv : String) (bd E Vexpr : SExpr) (W : Nat) (vNat : Nat → Nat)
    (hB : b.binders = [(xv, some bd)])
    (hA : b.assumes = some { ket := .w (.ketE (.var xv) (.range .q (.lit 0) E)) })
    (hE : b.ensures = some { ket := .w (.ketE Vexpr (.range .q (.lit 0) E)) })
    (hW : ∀ j : Nat, SExpr.evalF de fuel (c.withVar xv (j : ℂ)) E = (W : ℂ))
    (hV : ∀ j : Nat, SExpr.evalF de fuel (c.withVar xv (j : ℂ)) Vexpr = ((vNat j : Nat) : ℂ))
    (hdim : W ≤ dim)
    (hrun : ∀ j : Nat,
      c_eval C (pureOf dim (writeBits (List.range W) j (fun _ => false)))
        = pureOf dim (writeBits (List.range W) (vNat j) (fun _ => false))) :
    specTriple b de fuel c dim C := by
  refine specTriple_of_basis_relabel b de fuel c dim C _ _
    (fun c' => writeBits (List.range W) (toN (SExpr.evalF de fuel c' Vexpr)) (fun _ => false))
    hA hE rfl rfl ?_
  rw [hB]
  intro j _hj
  set cc := c.withVar xv ((j : Nat) : ℂ) with hcc
  have hlx : SExpr.evalF de fuel cc (SExpr.var xv) = ((j : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by simp [hcc, Ctx.withVar, Ctx.lookupVar])
  have hVj : toN (SExpr.evalF de fuel cc Vexpr) = vNat j := valN_toN (hV j)
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem de fuel cc E Vexpr W (vNat j) (hW j) (hV j) p hp
    refine ⟨by omega, ?_⟩
    simp only [hVj, writeBits_range, if_pos hlt]
    exact hval.symm
  · have hin : basisOf de fuel cc
        (Writer.ketE (SExpr.var xv) (Band.range Space.q (SExpr.lit 0) E)) (fun _ => false)
        = writeBits (List.range W) j (fun _ => false) := by
      simp only [basisOf, wires_range_zero de fuel cc E W (hW j), valN_toN hlx]
    simp only [hin, hVj]
    exact hrun j

/-- ⚠⚠ ANTI-VACUITY for §9d.  A driver with five hypotheses could be met by nothing and still be
    green; here every one is discharged at a REAL parse — `MeasAdder`'s `finalCxCascade` —
    in `CorpusMeasAdder` §9.  This local witness only shows the shape is inhabited at all: the
    IDENTITY channel on a one-wire band, with `vNat = id`. -/
theorem specTriple_of_range_row_is_satisfiable
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (hd : 1 ≤ dim)
    (hB : b.binders = [("x", some (SExpr.lit 2))])
    (hA : b.assumes = some { ket := .w (.ketE (.var "x") (.range .q (.lit 0) (.lit 1))) })
    (hE : b.ensures = some { ket := .w (.ketE (.var "x") (.range .q (.lit 0) (.lit 1))) }) :
    specTriple b de fuel c dim (Com.cskip : BaseCom dim) :=
  specTriple_of_range_row b de fuel c dim _ "x" _ _ _ 1 id hB hA hE
    (fun _ => valN_lit _ _ _ _)
    (fun j => valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
    hd (fun _ => rfl)

/-! ### §9e ★★★★★★ THE **STRIDED** BAND — `q[lo, hi : s)`, which §9 could not read

⚠ §9's `writeBits_range` reads a CONTIGUOUS band at base 0.  That is `MeasAdder`'s shape and
essentially nothing else's: `Shor`'s adder writes `|v⟩_q[base+1, base + 2*n : 2)` — a band at a
non-zero base with stride 2 — and 17 of the corpus's 19 remaining basis rows are in that file.
Without this section none of them can even state its `assumes`.

★ ONE NOTION, NOT TWO.  `strideWires a st n` covers both: the contiguous band is `st = 1`, and
`strideWires_zero_one` pins §9's `List.range n` as the `a = 0, st = 1` case, so this is a
generalisation of §9 rather than a second rail beside it.

★ Stated as the two facts a row actually uses — READ AT A CELL and UNTOUCHED OFF THE BAND — rather
than as one `if` over a divisibility test.  Both avoid division entirely, which matters because
`omega` cannot reason about `/` or `%` by a VARIABLE stride. -/

/-- the wires a band of `n` cells at base `a` and stride `st` names, LSB-first. -/
def strideWires (a st n : Nat) : List Nat := (List.range n).map (fun j => a + st * j)

/-- ★ **PEELING A TOP BIT OFF A TRUNCATION** — derived from `decodeReg`'s own two lemmas rather
than hunted for in `Nat`: `decodeReg` at the identity index IS `M % 2^n` when the state is `M`'s
bits, and `decodeReg_succ_eq` peels the top cell. -/
theorem mod_two_pow_succ (M n : Nat) :
    M % 2 ^ (n + 1) = M % 2 ^ n + (if Nat.testBit M n then 2 ^ n else 0) := by
  have h1 := FormalRV.BQAlgo.decodeReg_eq_mod_of_testBit (fun i => i) (n + 1) M
    (fun w => Nat.testBit M w) (fun _ _ => rfl)
  have h2 := FormalRV.BQAlgo.decodeReg_eq_mod_of_testBit (fun i => i) n M
    (fun w => Nat.testBit M w) (fun _ _ => rfl)
  have h3 := FormalRV.BQAlgo.decodeReg_succ_eq (fun i => i) n
    (fun w => Nat.testBit M w)
  rw [← h1, ← h2, h3]

theorem strideWires_length (a st n : Nat) : (strideWires a st n).length = n := by
  simp [strideWires]

/-- ★ **§9 IS THE `a = 0, st = 1` CASE** — the two sections are one notion. -/
theorem strideWires_zero_one (n : Nat) : strideWires 0 1 n = List.range n := by
  simp [strideWires]

theorem strideWires_succ (a st m : Nat) :
    strideWires a st (m+1) = strideWires a st m ++ [a + st * m] := by
  simp [strideWires, List.range_succ]

/-- ★★★★★ **READING A WIRE OUT OF A STRIDED BAND WRITE.**  Cell `j` holds bit `j`.
    ⚠ `0 < st` is what makes the cells DISTINCT; at `st = 0` every cell is the same wire and only
    the last write survives. -/
theorem writeBits_stride_at (a st v : Nat) (hst : 0 < st) :
    ∀ (n : Nat) (f : BasisFn) (j : Nat), j < n →
      writeBits (strideWires a st n) v f (a + st * j) = Nat.testBit v j := by
  intro n
  induction n with
  | zero => intro f j hj; omega
  | succ m ih =>
      intro f j hj
      have hz : (strideWires a st (m+1)).zipIdx
          = (strideWires a st m).zipIdx ++ [(a + st * m, m)] := by
        rw [strideWires_succ, List.zipIdx_append, strideWires_length]
        simp
      simp only [writeBits, hz, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hj' : j = m
      · subst hj'; simp [setAt]
      · have hb : ((a + st * j) == (a + st * m)) = false := by
          simp
          exact ⟨hj', by omega⟩
        simp only [setAt, hb, Bool.false_eq_true, if_false]
        exact ih f j (by omega)

/-- ★★★★★ …and a wire the band does NOT name keeps its old value.  ⚠ No `0 < st` needed: this is
    the `foldl_setAt_notMem` direction, which never has to distinguish the cells. -/
theorem writeBits_stride_off (a st v : Nat) :
    ∀ (n : Nat) (f : BasisFn) (w : Nat),
      (∀ i, i < n → w ≠ a + st * i) →
      writeBits (strideWires a st n) v f w = f w := by
  intro n
  induction n with
  | zero => intro f w _; rfl
  | succ m ih =>
      intro f w h
      have hz : (strideWires a st (m+1)).zipIdx
          = (strideWires a st m).zipIdx ++ [(a + st * m, m)] := by
        rw [strideWires_succ, List.zipIdx_append, strideWires_length]
        simp
      simp only [writeBits, hz, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hb : (w == (a + st * m)) = false := by simp [h m (by omega)]
      simp only [setAt, hb, Bool.false_eq_true, if_false]
      exact ih f w (fun i hi => h i (by omega))

/-- ★★★★ a CONTIGUOUS band at ANY base — §9's `wires_range_zero` generalised off `lo = 0`. -/
theorem wires_range_q (de : DefEnv) (F : Nat) (c : Ctx) (lo hi : SExpr) (a b : Nat)
    (hlo : SExpr.evalF de F c lo = (a : ℂ)) (hhi : SExpr.evalF de F c hi = (b : ℂ)) :
    Band.wires de F c (Band.range Space.q lo hi) = strideWires a 1 (b - a) := by
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires, valN_toN hlo, valN_toN hhi, hsp, Bool.false_eq_true, if_false]
  simp [strideWires]

/-- ★★★★ …and the STRIDED band.  ⚠ The cell count is `⌈(hi-lo)/st⌉`, written as
    `(b - a + st - 1) / st` exactly as `Band.wires` computes it — a row must not re-derive it. -/
theorem wires_strided_q (de : DefEnv) (F : Nat) (c : Ctx) (lo hi s : SExpr) (a b st : Nat)
    (hlo : SExpr.evalF de F c lo = (a : ℂ)) (hhi : SExpr.evalF de F c hi = (b : ℂ))
    (hs : SExpr.evalF de F c s = (st : ℂ)) (hst : 0 < st) :
    Band.wires de F c (Band.strided Space.q lo hi s)
      = strideWires a st ((b - a + st - 1) / st) := by
  have hsp : ((Space.q == Space.c) = false) := by decide
  have hst0 : (st == 0) = false := by simp; omega
  simp only [Band.wires, valN_toN hlo, valN_toN hhi, valN_toN hs, hsp, hst0,
             Bool.false_eq_true, if_false]
  simp [strideWires]

/-- ★★★★ the CELL COUNT of `q[qb, qb + st*n : st)` is `n`.  ⚠ `Band.wires` computes
    `⌈(hi-lo)/st⌉` as `(b - a + st - 1) / st`, and a row must not re-derive it — but it does have
    to be SHOWN equal to `n`, and that needs `0 < st` (at `st = 0` the band is empty). -/
theorem stride_cells (n st : Nat) (hst : 0 < st) : (st * n + st - 1) / st = n := by
  have he : st * n + st - 1 = (st - 1) + st * n := by omega
  rw [he, Nat.add_mul_div_left _ _ hst, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- a cell of a STRIDED band's `zipIdx`. -/
theorem stride_zipIdx_mem (a st n : Nat) (q : Nat × Nat)
    (hq : q ∈ (strideWires a st n).zipIdx) : q.2 < n ∧ q.1 = a + st * q.2 := by
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [strideWires, List.length_map, List.length_range, Nat.zero_add] at hlt
  simp only [strideWires, List.getElem_map, List.getElem_range, Nat.sub_zero] at hget
  exact ⟨hlt, hget⟩

/-- ★★★★ **A BAND WRITE ONLY READS THE BITS IT HAS CELLS FOR.**  Two values agreeing below `n`
    give the SAME band write.  ⚠ This is what lets a row quote `Nat.xor` (which `omega` and
    `Nat.testBit_xor` understand) while its `ensures` says `xorN` (which is a `define`): the two
    are equal on bits `< n` and the band never looks higher. -/
theorem writeBits_stride_congr (a st n : Nat) (hst : 0 < st) (V W : Nat) (f : BasisFn)
    (h : ∀ j, j < n → Nat.testBit V j = Nat.testBit W j) :
    writeBits (strideWires a st n) V f = writeBits (strideWires a st n) W f := by
  funext x
  by_cases hx : ∃ i, i < n ∧ x = a + st * i
  · obtain ⟨i, hi, rfl⟩ := hx
    rw [writeBits_stride_at a st V hst n f i hi, writeBits_stride_at a st W hst n f i hi]
    exact h i hi
  · push_neg at hx
    rw [writeBits_stride_off a st V n f x (fun i hi he => absurd he (hx i hi)),
        writeBits_stride_off a st W n f x (fun i hi he => absurd he (hx i hi))]

/-- ⚠⚠ **A `Nat`-VS-NOTATION SPELLING BRIDGE, AND IT IS LOAD-BEARING.**  Rail's
`valN_xor` concludes at `Nat.xor x y` (it is stated over `Nat`), while core's bit lemmas
(`Nat.testBit_xor`, `Nat.xor_zero`) are stated at the `^^^` notation.  The two are `rfl`, but
`rw` matches SYNTACTICALLY and reports "did not find an occurrence" — which reads like a wrong
lemma rather than a spelling.  One `rfl` bridge, used by every band row.

★ Moved here from `CainXu2026/Semantic/QclaBands.lean` (2026-08-26) when the shared
`Corpus.ConstPrepBasis` needed it: a spelling bridge is a rail fact, not a paper's. -/
theorem nat_xor_eq (x y : Nat) : Nat.xor x y = x ^^^ y := rfl

/-- ⚠ …and the SAME gap for AND.  `Nat.land` is what `andNN` is written over; core's
`Nat.testBit_land` is stated at `&&&`. -/
theorem nat_land_eq (x y : Nat) : Nat.land x y = x &&& y := rfl

/-- ★★★★★ **ONE UPDATE ON A STRIDED BAND** — §9c's twin, at stride 2 (the corpus's only stride).
    Writing `w`'s bit `j` onto `v`'s band write yields `w`'s, provided they agree off bit `j`.

    ⚠ The base state is ARBITRARY, not `fun _ => false`.  A gadget whose `assumes` is a TENSOR
    (`prepMasked`: `|f⟩_q[flag] ⊗ |u⟩_band`) writes the band on top of the earlier factor, so the
    band write's base carries the control qubit.  Nothing in the proof ever needed the zero base —
    `writeBits_stride_at`/`_off` are already stated over any `f`. -/
theorem update_writeBits_stride (a n v w j : Nat) (base : BasisFn) (hj : j < n)
    (hO : ∀ i, i ≠ j → Nat.testBit w i = Nat.testBit v i) :
    update (writeBits (strideWires a 2 n) v base) (a + 2*j) (Nat.testBit w j)
      = writeBits (strideWires a 2 n) w base := by
  funext x
  by_cases hx : ∃ i, i < n ∧ x = a + 2*i
  · obtain ⟨i, hi, rfl⟩ := hx
    rw [writeBits_stride_at a 2 w (by omega) n _ i hi]
    by_cases hij : i = j
    · subst hij
      simp only [update, eq_self_iff_true, if_true]
    · have hne : ¬ (a + 2*i = a + 2*j) := by omega
      simp only [update, if_neg hne]
      rw [writeBits_stride_at a 2 v (by omega) n _ i hi]
      exact (hO i hij).symm
  · push_neg at hx
    have hnj : ¬ (x = a + 2*j) := fun h => absurd h (hx j hj)
    simp only [update, if_neg hnj]
    rw [writeBits_stride_off a 2 v n _ x (fun i hi h => absurd h (hx i hi)),
        writeBits_stride_off a 2 w n _ x (fun i hi h => absurd h (hx i hi))]

/-- ★★★★★ **A ONE-WIRE BAND, AT ANY EXPRESSION.**  `wires_carry` was this at `.var "base"`;
    `prepMasked` names its control with `.var "flag"`, so the wire expression must stay open. -/
theorem wires_one_q (de : DefEnv) (F : Nat) (c : Ctx) (e : SExpr) (a : Nat)
    (he : SExpr.evalF de F c e = (a : ℂ)) :
    Band.wires de F c (Band.one Space.q e) = [a] := by
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires, valN_toN he, hsp, Bool.false_eq_true, if_false]
  simp

/-- ★★★★ the one-wire WRITE.  ⚠ `writeBits` closes over `setAt` (a `==` test) and `update` uses
    `=`; the two are propositionally but NOT definitionally equal, so this needs the case split. -/
theorem writeBits_one (w v : Nat) (f : BasisFn) :
    writeBits [w] v f = update f w (Nat.testBit v 0) := by
  funext x
  simp only [writeBits, List.zipIdx, List.foldl_cons, List.foldl_nil, setAt, update]
  by_cases hx : x = w <;> simp [hx]

/-- ⚠⚠ ANTI-VACUITY for §9e: it COMPUTES.  `|5⟩` over `q[1, 7 : 2)` names wires 1, 3, 5 and
    `5 = 0b101`, so wire 5 (cell 2) is SET. -/
theorem writeBits_stride_is_satisfiable :
    writeBits (strideWires 1 2 3) 5 (fun _ => false) 5 = true := by
  have h := writeBits_stride_at 1 2 5 (by omega) 3 (fun _ => false) 2 (by omega)
  simpa using h

/-! ## §10 ★★★★★★ THE LOOP, **LOWERED** — the last gap between `elabAt` and `c_eval_loop_basis`

⚠ §5 already proves that a fold of RELABELLING CELLS relabels by the corresponding fold
(`c_eval_loop_basis`), and `Elab.elab_forRange` already proves — by `rfl` — that elaborating a
`for` IS `unrollAsc`.  What nothing connected was the LOWERING in between: `unrollAsc` builds a
`Circ` fold and `c_eval_loop_basis` consumes a `Com` fold, and `Circ.toBaseCom` is an `Option`, so
the two could not meet.  That gap is why every `for` row in the corpus was unreachable.

★ Once this exists a loop row owes exactly what a straight-line row owes: each CELL lowers, and
each CELL relabels.  The trip count stays symbolic throughout — nothing is unrolled at a numeral. -/

/-- ★★★★★ **A `Circ` FOLD LOWERS TO THE MATCHING `Com` FOLD.**  Induction on the trip count; the
    `.seq` arm of `toBaseCom` is what makes the step go through, and `some`-ness is preserved
    because every cell is `some` by hypothesis. -/
theorem toBaseCom_unrollAsc (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k)) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off
        = some ((List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [FormalRV.QParam.unrollAsc_succ, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      show (match (FormalRV.QParam.unrollAsc g m).toBaseCom aenv dim env off,
                  (g m).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = _
      rw [ih, hg m]

/-- ★★★★★★ **THE LOOP ROW'S ONE RULE.**  Give the CELL's lowering and the CELL's basis action, and
    the whole `for` relabels by the fold — at a SYMBOLIC trip count.  This is `toBaseCom_unrollAsc`
    composed with §5's `c_eval_loop_basis`, and it is what a `for` row should cite. -/
theorem c_eval_forRange_basis {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim) (act : Nat → BasisFn → BasisFn)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k))
    (n : Nat)
    -- ⚠ BOUNDED — see §5: the cell at trip `k` may address wires that only `k < n` keeps inside
    -- `dim`.  The LOWERING (`hg`) is unbounded because it needs no bound; the ACTION is not.
    (hcell : ∀ k, k < n → ∀ f, c_eval (cell k) (pureOf dim f) = pureOf dim (act k f))
    (f : BasisFn) (C : BaseCom dim)
    (hC : (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off = some C) :
    c_eval C (pureOf dim f) = pureOf dim ((List.range n).foldl (fun h k => act k h) f) := by
  rw [toBaseCom_unrollAsc aenv dim env off g cell hg n] at hC
  cases hC
  exact c_eval_loop_basis cell act (List.range n)
    (fun k hk => hcell k (List.mem_range.mp hk)) f

/-- ⚠⚠ ANTI-VACUITY for §10, part 1: `hg` is INHABITED — a real cell really does lower. -/
theorem toBaseCom_unrollAsc_is_satisfiable (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    (FormalRV.QParam.unrollAsc (fun _ => Circ.X (.lit 0)) 2).toBaseCom aenv dim env 0
      = some ((List.range 2).foldl
                (fun acc _ => Com.useq acc (Com.embedU (BaseUCom.X (0 + 0)))) Com.cskip) :=
  toBaseCom_unrollAsc aenv dim env 0 _ _ (fun _ => rfl) 2

/-- ⚠⚠ ANTI-VACUITY for §10, part 2: `hcell` is INHABITED too, so the composite rule is not
    conditional on something unsatisfiable — a two-trip `X` loop flips wire 0 twice. -/
theorem c_eval_forRange_basis_is_satisfiable (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (h0 : 0 < dim) (f : BasisFn) (C : BaseCom dim)
    (hC : (FormalRV.QParam.unrollAsc (fun _ => Circ.X (.lit 0)) 2).toBaseCom aenv dim env 0
            = some C) :
    c_eval C (pureOf dim f)
      = pureOf dim ((List.range 2).foldl (fun h _ => update h 0 (!h 0)) f) :=
  c_eval_forRange_basis aenv env 0 _ (fun _ => Com.embedU (BaseUCom.X (0 + 0)))
    (fun _ h => update h 0 (!h 0)) (fun _ => rfl) 2
    (fun _ _ h => c_eval_x_basis dim 0 h0 h) f C hC


/-! ### §10b ★★★★★★ THE **DESCENDING** LOOP, LOWERED — the `Com`-level twin of §10

⚠⚠ **§12b SHIPPED `toBaseCom_downFrom_gate` AND NOTHING AT THE PLAIN `Com` LEVEL.**  That one
concludes at `gateCom dim (downGate …)`, i.e. it is only usable by a row that is TRANSPLANTING from
an existing `Gate` tree.  A row whose descending loop has no `Gate` twin — Cain–Xu's
`qclaFanoutInv`, whose cell is an `if` over a tree index — had nothing: §10's `toBaseCom_unrollAsc`
covers `for lo ≤ k < hi` and there was no `for hi > k ≥ lo` counterpart.

★ A THIRD DISTINCT INDUCTION, and `Elab.lean` says so outright: `downFrom_succ` changes the SEED,
not the tail, so the seed must be generalised.  `unrollAsc` appends at the END (seed-independent),
`unrollHead` prepends and SHIFTS, `downFrom` changes the SEED.  Three shapes, three lemmas.

★ The fold it produces is over `(List.range n).reverse`, which is exactly what §5's
`c_eval_foldl_basis` already consumes — that rule was stated over an ARBITRARY list precisely so
the loop's DIRECTION is not baked into it.  So the semantics half needs no new induction at all. -/

theorem toBaseCom_downFrom {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k)) :
    ∀ (n : Nat) (seedC : Circ) (seedB : BaseCom dim),
      seedC.toBaseCom aenv dim env off = some seedB →
      (FormalRV.QParam.downFrom g seedC n).toBaseCom aenv dim env off
        = some (((List.range n).reverse).foldl (fun acc k => Com.useq acc (cell k)) seedB) := by
  intro n
  induction n with
  | zero => intro seedC seedB hs; simpa using hs
  | succ m ih =>
      intro seedC seedB hs
      rw [FormalRV.QParam.downFrom_succ]
      rw [ih (seedC ⨾ g m) (Com.useq seedB (cell m)) (by
        show (match seedC.toBaseCom aenv dim env off, (g m).toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y)
              | _, _ => none) = _
        rw [hs, hg m])]
      congr 1
      rw [List.range_succ, List.reverse_append]
      simp

/-- ★ …and from the `skip` seed, which is what `elab_forRangeDown` actually produces. -/
theorem toBaseCom_unrollDown {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k)) (n : Nat) :
    (FormalRV.QParam.unrollDown g n).toBaseCom aenv dim env off
      = some (((List.range n).reverse).foldl
          (fun acc k => Com.useq acc (cell k)) (Com.cskip : BaseCom dim)) :=
  toBaseCom_downFrom aenv env off g cell hg n Circ.skip Com.cskip rfl

/-- ★★★★★★ **THE DESCENDING LOOP ROW'S ONE RULE**, the exact twin of §10's
    `c_eval_forRange_basis`.  ⚠ The cell hypothesis is bounded by MEMBERSHIP in
    `(List.range n).reverse` — same list, same elements, so `List.mem_reverse` + `List.mem_range`
    is the one step a use site pays. -/
theorem c_eval_forRangeDown_basis {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim) (act : Nat → BasisFn → BasisFn)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k))
    (n : Nat)
    (hcell : ∀ k, k < n → ∀ f, c_eval (cell k) (pureOf dim f) = pureOf dim (act k f))
    (f : BasisFn) (C : BaseCom dim)
    (hC : (FormalRV.QParam.unrollDown g n).toBaseCom aenv dim env off = some C) :
    c_eval C (pureOf dim f)
      = pureOf dim (((List.range n).reverse).foldl (fun h k => act k h) f) := by
  rw [toBaseCom_unrollDown aenv env off g cell hg n] at hC
  cases hC
  exact c_eval_foldl_basis cell act ((List.range n).reverse)
    (fun k hk => hcell k (List.mem_range.mp (List.mem_reverse.mp hk))) Com.cskip f f rfl

/-- ⚠⚠ ANTI-VACUITY for §10b: the descending fold really does run its cells in DESCENDING order,
    which is the only thing distinguishing it from §10.  Two trips of `X` on wires `0` and `1`
    produce the fold `[1, 0]`, not `[0, 1]`. -/
theorem toBaseCom_unrollDown_is_descending (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    (FormalRV.QParam.unrollDown (fun k => Circ.X (.lit k)) 2).toBaseCom aenv dim env 0
      = some (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.X (0 + 1))))
                (Com.embedU (BaseUCom.X (0 + 0)))) :=
  toBaseCom_unrollDown aenv env 0 _ (fun k => Com.embedU (BaseUCom.X (0 + k))) (fun _ => rfl) 2

/-! ## §11 PHASE and Σ — the two arms `specTriple`'s state-equality branch needs -/

/-- ★★★★★ **A SCALAR KET IS THAT SCALAR TIMES THE KET.**  `e * ket` multiplies every amplitude in
    `Ket.denote`'s list, and `toVec` is a `•`-weighted sum over that list, so the scalar factors
    straight out. -/
theorem toVec_smul (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (e : SExpr) (k : Ket) :
    Ket.toVec de fuel c dim (.smul e k)
      = (SExpr.evalF de fuel c e) • Ket.toVec de fuel c dim k := by
  simp only [Ket.toVec, Ket.denote, List.map_map, List.smul_sum, Function.comp_def, SemigroupAction.mul_smul]

/-- the list fact `List.sum_flatMap` does not have: a flattened sum is the sum of the sums. -/
theorem sum_flatMap {α β : Type*} [AddMonoid β] (l : List α) (g : α → List β) :
    (l.flatMap g).sum = (l.map (fun x => (g x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- ★★ **A MATRIX DISTRIBUTES OVER A `List.sum` OF VECTORS.**  `toVec_sum` below hands a Σ row a
`List.map … |>.sum`, and a conjugation row then has to push its matrix inside — this is that step.

★ Moved here from `Corpus/Grover/Proof.lean` (2026-08-26) when `Gidney2025.prog`'s `cxCascade`
needed it: a two-line matrix fact is a RAIL lemma, not one corpus file's. -/
theorem mul_list_sum {dim : Nat} {ι : Type*} (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (v : ι → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (l : List ι) :
    M * (l.map v).sum = (l.map (fun j => M * v j)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Matrix.mul_add, ih]

/-- ★★★★★ **A Σ KET IS THE SUM OF ITS INSTANCES.**  `Σ v < e . ket` is CONCATENATION of the
    branches (`Ket.denote`'s `flatMap`), and `toVec`'s sum distributes over concatenation. -/
theorem toVec_sum (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (v : String) (bd : SExpr) (k : Ket) :
    Ket.toVec de fuel c dim (.sum v bd k)
      = ((List.range (toN (SExpr.evalF de fuel c bd))).map
           (fun j => Ket.toVec de fuel (c.withVar v (j : ℂ)) dim k)).sum := by
  simp only [Ket.toVec, Ket.denote, List.map_flatMap, sum_flatMap, List.map_map,
             Function.comp_def]

/-- ★★★★★ **A SUM OF KETS IS THE SUM OF THEIR VECTORS.**  `Ket.denote`'s `.add` arm is
    CONCATENATION, and `toVec`'s `List.sum` distributes over it.

    ⚠⚠ THE THIRD ARM, AND THE LAST ONE `§11` WAS MISSING.  `Ket` has five constructors — `w`,
    `smul`, `sum`, `add`, `ampAt` — and this section covered only `smul` and `sum`.  `rzLadder`'s
    `assumes {{ |0⟩_q[q0] + |1⟩_q[q0] }}` is a `.add`, and it is the first row to need it.
    ⚠ `ampAt` (`α(x)`, which `gadgetPaper` needs) is STILL uncovered — it reads `Ctx.lookupAmp`
    and has no lemma here. -/
theorem toVec_add (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (l r : Ket) :
    Ket.toVec de fuel c dim (.add l r)
      = Ket.toVec de fuel c dim l + Ket.toVec de fuel c dim r := by
  simp only [Ket.toVec, Ket.denote, List.map_append, List.sum_append]

/-- ⚠⚠ ANTI-VACUITY: it COMPUTES, and on a pair that is not a scalar multiple of one another —
    a witness at `l = r` would be met by `2 • toVec l` and would not exercise the concatenation. -/
theorem toVec_add_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) :
    Ket.toVec de fuel c dim
        (.add (.w (.ketConst false (.one .q (.lit 0)))) (.w (.ketConst true (.one .q (.lit 0)))))
      = Ket.toVec de fuel c dim (.w (.ketConst false (.one .q (.lit 0))))
        + Ket.toVec de fuel c dim (.w (.ketConst true (.one .q (.lit 0)))) :=
  toVec_add de fuel c dim _ _

/-- ⚠⚠ ANTI-VACUITY: both rules COMPUTE; neither is conditional on anything unsatisfiable. -/
theorem toVec_smul_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (k : Ket) :
    Ket.toVec de fuel c dim (.smul (SExpr.lit 2) k)
      = (((2 : Nat)) : ℂ) • Ket.toVec de fuel c dim k := by
  rw [toVec_smul, valN_lit]

theorem toVec_sum_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (k : Ket)
    (hb : toN (SExpr.evalF de fuel c (SExpr.lit 1)) = 1) :
    Ket.toVec de fuel c dim (.sum "j" (SExpr.lit 1) k)
      = Ket.toVec de fuel (c.withVar "j" ((0 : Nat) : ℂ)) dim k := by
  rw [toVec_sum, hb]
  simp


/-! ## §12 ★★★★★★ THE `Gate` LAYER, ON THE CORPUS RAIL — **REUSE, DO NOT RE-PROVE**

⚠⚠ **`FormalRV/Arithmetic/` ALREADY CONTAINS THE SEMANTIC CORRECTNESS OF VANILLA SHOR'S
ARITHMETIC** — the previous design's `Gate` IR, with `Cuccaro/`, `RippleCarryAdder/`,
`ModularAdder/`, `ModMult/`, `ModExp/` and their headline theorems (`cuccaro_adder_correct`,
`cuccaro_adder_correct_full`, `gidney_adder_forward_with_propagation_applyNat`, …).  Those are the
SAME circuits `Shor.prog` and `MeasAdder.prog` describe: `cuccaro_MAJ a b c` is
`CX c b ; CX c a ; CCX a b c`, which is the corpus's `MAJ` gadget verbatim, and
`cuccaro_n_bit_adder_full` is `majChain ⨾ umaChainRev`, which is the corpus's `adder`.
Re-deriving any of it here would be the largest second rail in the tree
(`search-for-the-parametric-calculus-before-hand-rolling`).

★ AND THE JOIN IS ONE INDUCTION, because the two layers already agree on the BASIS ACTION:
`Gate.applyNat`'s arms are LITERALLY §2's conclusions —
`Gate.applyNat (CX c t) f = update f t (xor (f t) (f c))` is `c_eval_cx_basis`'s right-hand side.
So the `Gate` tree's `Com` lowering relabels by `Gate.applyNat`, and every theorem in
`FormalRV/Arithmetic/` about `Gate.applyNat` becomes a statement about `c_eval`.

⚠ WHAT THIS DOES **NOT** DO.  It does not connect a `.prog` gadget to a `Gate` tree — that is the
row's job, and for a loop gadget it is an induction relating `unrollHead`/`unrollDown`'s lowering
to `cuccaro_maj_chain`/`cuccaro_uma_chain_reverse`'s recursion.  This section removes the
SEMANTICS from that job and leaves only the SHAPE. -/

/-- enlarging the dimension preserves well-typedness. -/
theorem gate_wellTyped_mono {dim dim' : Nat} {g : Gate}
    (h : Gate.WellTyped dim g) (hle : dim ≤ dim') : Gate.WellTyped dim' g := by
  induction g with
  | I => show 0 < dim'; have : 0 < dim := h; omega
  | X q => show q < dim'; have : q < dim := h; omega
  | CX a b =>
      obtain ⟨h1, h2, h3⟩ := h
      exact (⟨by omega, by omega, h3⟩ : a < dim' ∧ b < dim' ∧ a ≠ b)
  | CCX a b c =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact (⟨by omega, by omega, by omega, h4, h5, h6⟩ :
        a < dim' ∧ b < dim' ∧ c < dim' ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
  | seq g1 g2 ih1 ih2 => obtain ⟨h1, h2⟩ := h; exact ⟨ih1 h1, ih2 h2⟩

/-- the `Com` chain a `Gate` tree lowers to — the shape `Circ.toBaseCom` produces for a `.seq`
    chain of gate leaves. -/
noncomputable def gateCom (dim : Nat) : Gate → BaseCom dim
  | .I         => Com.cskip
  | .X q       => Com.embedU (BaseUCom.X q)
  | .CX c t    => Com.embedU (BaseUCom.CNOT c t)
  | .CCX a b c => Com.embedU (BaseUCom.CCX a b c)
  | .seq g h   => Com.useq (gateCom dim g) (gateCom dim h)

/-- ★★★★★★ **A `Gate` TREE IS A CONJUGATION BY ITS OWN UNITARY.**  `c_eval_gateCom` below says
what the tree does to a BASIS state; this says what it does to an ARBITRARY one, and that is what a
row over a SUPERPOSITION needs — `specTriple_of_conjugation` wants a matrix, not a basis action.

⚠ `Gate.I` IS WHERE `0 < dim` ENTERS (it is `Gate.WellTyped`'s whole content there): `gateCom` maps
it to `Com.cskip` whose `c_eval` is the identity, while `Gate.toUCom` maps it to `BaseUCom.ID 0`
whose matrix is `pad_u dim 0 σi` — the identity only when the register is non-empty.  That is
`Ex1_ParallelH`'s recorded defect D5, met again from the other side. -/
theorem c_eval_gateCom_conj {dim : Nat} : ∀ (g : Gate), Gate.WellTyped dim g →
    ∀ (ρ : DensityMat dim),
      c_eval (gateCom dim g) ρ
        = uc_eval (Gate.toUCom dim g) * ρ * (uc_eval (Gate.toUCom dim g))ᴴ := by
  intro g
  induction g with
  | I =>
      intro hwt ρ
      show ρ = _
      rw [show Gate.toUCom dim Gate.I = (BaseUCom.ID 0 : BaseUCom dim) from rfl,
        uc_eval_ID_eq_one hwt, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  | X q => intro _ ρ; exact c_eval_embedU _ ρ
  | CX a b => intro _ ρ; exact c_eval_embedU _ ρ
  | CCX a b c => intro _ ρ; exact c_eval_embedU _ ρ
  | seq g1 g2 ih1 ih2 =>
      intro hwt ρ
      obtain ⟨h1, h2⟩ := hwt
      show c_eval (gateCom dim g2) (c_eval (gateCom dim g1) ρ) = _
      rw [ih1 h1 ρ, ih2 h2 _]
      show _ = uc_eval (Gate.toUCom dim g2) * uc_eval (Gate.toUCom dim g1) * ρ *
        (uc_eval (Gate.toUCom dim g2) * uc_eval (Gate.toUCom dim g1)).conjTranspose
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- ★★★★★★ **A WELL-TYPED `Gate` TREE RELABELS BY `Gate.applyNat`.**  One induction, four leaves,
    each of which is one of §2's corollaries applied verbatim.  This is the whole bridge from the
    `FormalRV/Arithmetic/` correctness layer onto `c_eval`. -/
theorem c_eval_gateCom {dim : Nat} : ∀ (g : Gate), Gate.WellTyped dim g → ∀ (f : BasisFn),
    c_eval (gateCom dim g) (pureOf dim f) = pureOf dim (Gate.applyNat g f) := by
  intro g
  induction g with
  | I => intro _ f; rfl
  | X q => intro h f; exact c_eval_x_basis dim q h f
  | CX c t =>
      intro h f
      obtain ⟨hc, ht, hct⟩ := h
      exact c_eval_cx_basis dim c t hc ht hct f
  | CCX a b c =>
      intro h f
      obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
      exact c_eval_ccx_basis dim a b c ha hb hc hab hac hbc f
  | seq g1 g2 ih1 ih2 =>
      intro h f
      obtain ⟨h1, h2⟩ := h
      show c_eval (gateCom dim g2) (c_eval (gateCom dim g1) (pureOf dim f)) = _
      rw [ih1 h1 f, ih2 h2 (Gate.applyNat g1 f)]
      rfl

/-! ### §12b THE HEAD-FIRST LOOP, AS A `Gate` TREE — the SHAPE half of the reuse

★ §12 removed the SEMANTICS from a reused row; this removes the SHAPE for the head-first loop,
which is the one `FormalRV/Arithmetic/`'s chains are written in.  The two recursions already line
up: `unrollHead_succ` peels the FRONT with a SHIFTED body, and `cuccaro_maj_chain (n+1) q` is
`MAJ q ⨾ cuccaro_maj_chain n (q+2)` — the same peel, with the shift realised as `q ↦ q+2`.

⚠ This is the HEAD-first analogue of §10's `toBaseCom_unrollAsc`, and it is a genuinely different
induction: `unrollAsc` appends at the END (seed-independent), `unrollHead` prepends and shifts, so
the trip function must be generalised in the induction. -/

/-- the `Gate` tree a HEAD-FIRST loop builds. -/
def headGate (gt : Nat → Gate) : Nat → Gate
  | 0     => Gate.I
  | n + 1 => Gate.seq (gt 0) (headGate (fun k => gt (k + 1)) n)

/-- ★★★★★ **A HEAD-FIRST `Circ` LOOP LOWERS TO THE MATCHING `Gate` TREE.**  With §12 this is a
    reused chain's whole obligation: give the CELL's `Gate`, get the loop's. -/
theorem toBaseCom_unrollHead_gate {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∀ (n : Nat) (g : Nat → Circ) (gt : Nat → Gate),
      (∀ k, (g k).toBaseCom aenv dim env off = some (gateCom dim (gt k))) →
      (FormalRV.QParam.unrollHead g n).toBaseCom aenv dim env off
        = some (gateCom dim (headGate gt n)) := by
  intro n
  induction n with
  | zero => intro g gt _; rfl
  | succ m ih =>
      intro g gt hg
      rw [FormalRV.QParam.unrollHead_succ]
      show (match (g 0).toBaseCom aenv dim env off,
                  (FormalRV.QParam.unrollHead (fun k => g (k+1)) m).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = _
      rw [hg 0, ih (fun k => g (k+1)) (fun k => gt (k+1)) (fun k => hg (k+1))]
      rfl

/-- the `Gate` tree a DESCENDING loop builds, from an explicit seed — `downFrom`'s shape. -/
def downGate (gt : Nat → Gate) : Gate → Nat → Gate
  | seed, 0     => seed
  | seed, n + 1 => downGate gt (Gate.seq seed (gt n)) n

/-- ★★★★★ a DESCENDING `Circ` loop lowers to the matching `Gate` tree.
    ⚠ A THIRD distinct induction: `downFrom_succ` changes the SEED, not the tail, so the seed must
    be generalised — `Elab.lean` says outright that the descending shape has no seed-independent
    peel rule. -/
theorem toBaseCom_downFrom_gate {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (gt : Nat → Gate)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (gateCom dim (gt k))) :
    ∀ (n : Nat) (seedC : Circ) (seedG : Gate),
      seedC.toBaseCom aenv dim env off = some (gateCom dim seedG) →
      (FormalRV.QParam.downFrom g seedC n).toBaseCom aenv dim env off
        = some (gateCom dim (downGate gt seedG n)) := by
  intro n
  induction n with
  | zero => intro seedC seedG hs; exact hs
  | succ m ih =>
      intro seedC seedG hs
      rw [FormalRV.QParam.downFrom_succ]
      refine ih (seedC ⨾ g m) (Gate.seq seedG (gt m)) ?_
      show (match seedC.toBaseCom aenv dim env off, (g m).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = _
      rw [hs, hg m]
      rfl

/-- ★ the descending tree ALSO peels its LOWEST index at the OUTSIDE — which is the end
    `cuccaro_uma_chain_reverse` peels.  ⚠ Generalise the seed; the two ends are different. -/
theorem downGate_succ_outer (gt : Nat → Gate) :
    ∀ (n : Nat) (seed : Gate),
      downGate gt seed (n+1) = Gate.seq (downGate (fun k => gt (k+1)) seed n) (gt 0) := by
  intro n
  induction n with
  | zero => intro seed; rfl
  | succ m ih => intro seed; exact ih (Gate.seq seed (gt (m+1)))

/-! ### §12b′ ★★★★★★ THE **ASCENDING** ARM — the shape §12b was missing, and it is the common one

⚠⚠ **§12b SHIPPED `headGate` AND `downGate` AND NO ASCENDING ANALOGUE**, although `unrollAsc` (§10)
is by far the most frequent loop shape in the corpus.  The consequence was three hand-written
copies of one induction, each re-proving that a `foldl` of `Com.useq`s is a `gateCom` of a
left-nested `Gate.seq`:

  * `CorpusShor.pcFold_eq_gateCom`      — `prepConst`'s `X`-wall
  * `CorpusShor.prefixFold_eq_gateCom`  — `modmult_prefix_gate`
  * `CorpusArithGidney.fcFold_eq_gateCom` — `gidney_final_cx_cascade`

They differ only in which `Nat → Gate` they name.  This is the one lemma; each of the three is an
instance of it plus a `rfl`-shaped identification of the family.

★ `ascGate` is the SAME recursion the corpus's ascending families already use —
`| 0 => I | n+1 => seq (acc n) (cell n)`.  A family written that way lowers by `rfl` at the step.
⚠ A family written with a SPECIAL CASE at `1` (as `RippleCarryAdderDef.lean`'s three cascades are)
does **not**: it differs from `ascGate` by exactly one leading `Gate.I`, and since
`gateCom dim Gate.I = Com.cskip` while `Com.useq Com.cskip x` is not `x` as a TERM, such a family
cannot be pinned by a `gateCom` equality at all.  It needs an `applyNat`-level bridge, where the
`I` vanishes.  That is a property of the definition, not of this rule. -/

/-- the `Gate` tree an ASCENDING loop builds — left-nested, seeded at `I`. -/
def ascGate (gt : Nat → Gate) : Nat → Gate
  | 0     => Gate.I
  | n + 1 => Gate.seq (ascGate gt n) (gt n)

/-- ★★★★★ **AN ASCENDING `Circ` LOOP LOWERS TO THE MATCHING `Gate` TREE** — the third and last of
    §12b's three inductions, and the one its consumers had been open-coding. -/
theorem toBaseCom_unrollAsc_gate {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (gt : Nat → Gate)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (gateCom dim (gt k))) :
    ∀ n, (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off
        = some (gateCom dim (ascGate gt n)) := by
  intro n
  rw [toBaseCom_unrollAsc aenv dim env off g (fun k => gateCom dim (gt k)) hg n]
  congr 1
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

/-- ★★★★★★ **A LOOP IS ITS `p`-TH TRIP, WHEN EVERY OTHER TRIP IS THE IDENTITY ON WHAT IT SEES.**

⚠⚠ THE HYPOTHESES ARE ABOUT ONE STATE, NOT ABOUT LOCALITY.  A frame lemma (“cell `q` writes only
its own block”) would be the obvious route and is much more work; this asks only that cells other
than `p` fix the TWO states the loop ever presents them — the input, and the input after trip `p`.
That is exactly what a runway row can supply, because its writer names ONE piece and `basisOf`
pads every other piece with `|0⟩`, on which the gadget is the identity. -/
theorem ascGate_only_trip (gt : Nat → Gate) (p : Nat) (f : BasisFn) :
    ∀ m, (∀ q, q < m → q ≠ p → Gate.applyNat (gt q) f = f) →
      (∀ q, q < m → q ≠ p →
        Gate.applyNat (gt q) (Gate.applyNat (gt p) f) = Gate.applyNat (gt p) f) →
      Gate.applyNat (ascGate gt m) f = if p < m then Gate.applyNat (gt p) f else f := by
  intro m
  induction m with
  | zero => intro _ _; rw [if_neg (by omega)]; rfl
  | succ M ih =>
      intro hidf hidg
      show Gate.applyNat (gt M) (Gate.applyNat (ascGate gt M) f) = _
      rw [ih (fun q hq => hidf q (by omega)) (fun q hq => hidg q (by omega))]
      by_cases hpM : p < M
      · rw [if_pos hpM, if_pos (by omega), hidg M (by omega) (by omega)]
      · by_cases hpe : p = M
        · subst hpe; rw [if_neg (by omega), if_pos (by omega)]
        · rw [if_neg hpM, if_neg (by omega), hidf M (by omega) (by omega)]

/-- ⚠⚠ ANTI-VACUITY: the hypotheses are INHABITED and the conclusion is NOT the identity — three
    trips, only trip 1 does anything, and it flips wire 0. -/
theorem ascGate_only_trip_is_satisfiable :
    Gate.applyNat (ascGate (fun q => if q = 1 then Gate.X 0 else Gate.I) 3)
      (fun _ => false) 0 = true := by
  rw [ascGate_only_trip (fun q => if q = 1 then Gate.X 0 else Gate.I) 1 (fun _ => false) 3
      (fun q _ hq => by simp only [if_neg hq]; rfl)
      (fun q _ hq => by simp only [if_neg hq]; rfl), if_pos (by omega)]
  simp only [if_pos rfl]
  rfl

/-- ⚠⚠ ANTI-VACUITY for §12b′: the ascending tree is INHABITED and the rule computes — two `X`
    cells really do fold to `I ⨾ X ⨾ X`. -/
theorem toBaseCom_unrollAsc_gate_is_satisfiable (dim : Nat) :
    ascGate (fun _ => Gate.X 0) 2 = Gate.seq (Gate.seq Gate.I (Gate.X 0)) (Gate.X 0) := rfl

/-! ### §12b‴ ★★★★★★ **THE ASCENDING-FAMILY META-RULE** — *"a legacy `| 0 => I | k+1 => seq (aux k)
(cell k)` recursion IS `ascGate cell`"*, proved ONCE

⚠⚠ **THIS EXISTED TEN TIMES BY HAND BEFORE IT EXISTED ONCE HERE.**  `prepareConstRead_eq_ascGate`,
`prepareMaskedConstRead_eq_ascGate`, `sqir_prepareMaskedConstRead_eq_ascGate`,
`gidney_final_cx_eq_ascGate`, and six more added 2026-08-24 for the multiplier and the three swap
families — every one the SAME four lines:

    intro n; induction n with
    | zero => rfl
    | succ m ih => show Gate.seq (legacy m) _ = Gate.seq (ascGate _ m) _
                   rw [ih]
                   <cell tidy>

The induction never varied.  Only the `<cell tidy>` did, and that is a fact about ONE CELL, not
about the fold — so it belongs in a hypothesis, where it is stated once and read once.  This is
`resource-needs-meta-rules-not-per-case-theorems` applied to the circuit column.

★ **BOTH HYPOTHESES ARE `rfl` FOR EVERY LEGACY RECURSION OF THIS SHAPE**, because that shape IS
`ascGate`'s.  So the typical instance is a one-liner, and a family whose cell is spelled differently
(`cond`/`bif` against `if … = true`, `read_idx k` against `3*k`) pays for the difference exactly
once, at `hs`, instead of inside an induction. -/
/-! ### §12b⁗ ★★★★★★ **THE TWO NESTINGS COMPUTE THE SAME FUNCTION** — `ascGate` ⇄ `headGate`

⚠⚠ **§12b SHIPPED BOTH NESTINGS AND NO BRIDGE BETWEEN THEM, AND THAT IS A REAL OBSTRUCTION, NOT
AN AESTHETIC ONE.**  `Gate.seq` is a CONSTRUCTOR, so `((I;g₀);g₁);g₂` and `g₀;(g₁;(g₂;I))` are
DIFFERENT TERMS — the exact defect `corpus-gates-are-not-term-equal-to-arithmetic-legacy` records,
where five factors in the same order but a different nesting broke a whole chain.

★ WHO NEEDS IT.  A `.prog` loop written `for lo ≤ k < hi` elaborates to `unrollAsc`, i.e. `ascGate`
(LEFT-nested).  Several legacy chains are RIGHT-nested — `cuccaro_maj_chain (n+1) q = MAJ q ⨾
cuccaro_maj_chain n (q+2)` is `headGate`'s shape.  `Shor.prog` dodged this by writing its
`majChain` with `forRangeH`; `CainXu2026.prog`'s `relocMajChain` and `GE2021.prog`'s do NOT —
they are plain ascending `for` loops over the SAME legacy chain.  Without this bridge every such
transplant is blocked on a re-association that cannot be `rfl`.

★★ AND THE BRIDGE IS AT THE **`BasisFn`** LEVEL, WHERE IT IS FREE: `Gate.applyNat (seq a b) f` is
`applyNat b (applyNat a f)`, and function composition IS associative even though `Gate.seq` is not.
So the two trees are unequal as TERMS and equal as ACTIONS — which is all §4's driver ever asks
for.  ⚠ Do NOT look for a `Gate`-level equality; there is none, and chasing one is the trap. -/

/-- ★★★★★ a HEAD-first chain also peels its LAST cell — semantically.  ⚠ The induction must
    generalise BOTH the cell family and the state: the recursive call is at `gt ∘ succ`, not `gt`. -/
theorem applyNat_headGate_succ (gt : Nat → Gate) :
    ∀ (n : Nat) (f : BasisFn),
      Gate.applyNat (headGate gt (n+1)) f
        = Gate.applyNat (gt n) (Gate.applyNat (headGate gt n) f) := by
  intro n
  induction n generalizing gt with
  | zero => intro f; rfl
  | succ m ih =>
      intro f
      show Gate.applyNat (headGate (fun k => gt (k+1)) (m+1)) (Gate.applyNat (gt 0) f) = _
      rw [ih (fun k => gt (k+1)) (Gate.applyNat (gt 0) f)]
      rfl

/-- ★ `ascGate`'s two computation rules at `Gate.applyNat`, which every fold over it opens
with.  Moved here from `Corpus.RunwayAddBasis` (2026-08-26) when a second module needed
them — they are facts about `ascGate`, not about the runway. -/
theorem applyNat_ascGate_zero (gt : Nat → Gate) (f : BasisFn) :
    FormalRV.BQAlgo.Gate.applyNat (ascGate gt 0) f = f := rfl

theorem applyNat_ascGate_succ (gt : Nat → Gate) (m : Nat) (f : BasisFn) :
    FormalRV.BQAlgo.Gate.applyNat (ascGate gt (m + 1)) f
      = FormalRV.BQAlgo.Gate.applyNat (gt m)
          (FormalRV.BQAlgo.Gate.applyNat (ascGate gt m) f) := rfl

/-- ★★★★★★ **THE BRIDGE.**  The ascending and head-first trees over the same cells are the same
    BASIS ACTION.  This is what lets a plain `for` loop in a `.prog` reuse a right-nested legacy
    chain's correctness theorem. -/
theorem applyNat_ascGate_eq_headGate (gt : Nat → Gate) :
    ∀ (n : Nat) (f : BasisFn),
      Gate.applyNat (ascGate gt n) f = Gate.applyNat (headGate gt n) f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ m ih =>
      intro f
      show Gate.applyNat (gt m) (Gate.applyNat (ascGate gt m) f) = _
      rw [ih f, ← applyNat_headGate_succ gt m f]

/-- ⚠⚠ ANTI-VACUITY, and it is the check that matters: the two trees really ARE different TERMS,
    so the theorem above is not a restatement of `rfl`.  At two cells on distinct wires the
    nestings differ syntactically while their actions agree. -/
theorem ascGate_ne_headGate_as_terms :
    ascGate (fun k => Gate.X k) 2 ≠ headGate (fun k => Gate.X k) 2 := by decide

theorem applyNat_ascGate_eq_headGate_is_satisfiable (f : BasisFn) :
    Gate.applyNat (ascGate (fun k => Gate.X k) 2) f
      = Gate.applyNat (headGate (fun k => Gate.X k) 2) f :=
  applyNat_ascGate_eq_headGate _ 2 f

theorem ascGate_of_recursion {gt aux : Nat → Gate}
    (h0 : aux 0 = Gate.I) (hs : ∀ k, aux (k + 1) = Gate.seq (aux k) (gt k)) :
    ∀ n, aux n = ascGate gt n := by
  intro n
  induction n with
  | zero => exact h0
  | succ m ih =>
      rw [hs m, ih]
      -- ⚠⚠ THE TRAILING `rfl` IS NOT DECORATION, AND THIS IS THE THIRD TIME THE SAME WALL APPEARED
      --   on 2026-08-24 (after `target_idx` and `modMultInPlace`).  `rw` finishes with a `rfl` at
      --   REDUCIBLE transparency, and `ascGate` is a plain `def`, so `ascGate gt (m+1)` does NOT
      --   unfold to `Gate.seq (ascGate gt m) (gt m)` for it.  A separate `rfl` runs at default
      --   transparency and closes.  **If a `rw` leaves a goal that looks definitionally true, it
      --   is almost always a plain `def` on one side.**
      rfl

/-- ⚠ ANTI-VACUITY for §12b‴: the meta-rule FIRES on a real recursion of the shape it describes, and
    the result is the tree §12b′ expects — not a fold of `Gate.I`. -/
theorem ascGate_of_recursion_is_satisfiable :
    (fun n => Nat.rec Gate.I (fun k acc => Gate.seq acc (Gate.X k)) n) 2
      = ascGate (fun k => Gate.X k) 2
    ∧ ascGate (fun k => Gate.X k) 2 = Gate.seq (Gate.seq Gate.I (Gate.X 0)) (Gate.X 1) :=
  ⟨ascGate_of_recursion (gt := fun k => Gate.X k) rfl (fun _ => rfl) 2, rfl⟩

/-- ★ the seed comes OUT of a descending tree: running `downGate gt seed n` is running `seed` and
then the seedless tree.  ⚠ Needed because `downGate`'s own recursion ABSORBS a cell into the seed,
so no statement about `downGate gt Gate.I _` can be peeled without this. -/
theorem applyNat_downGate_seed (gt : Nat → Gate) :
    ∀ (n : Nat) (seed : Gate) (f : BasisFn),
      Gate.applyNat (downGate gt seed n) f
        = Gate.applyNat (downGate gt Gate.I n) (Gate.applyNat seed f) := by
  intro n
  induction n with
  | zero => intro seed f; rfl
  | succ m ih =>
      intro seed f
      show Gate.applyNat (downGate gt (Gate.seq seed (gt m)) m) f = _
      rw [ih (Gate.seq seed (gt m)) f]
      show _ = Gate.applyNat (downGate gt (Gate.seq Gate.I (gt m)) m) (Gate.applyNat seed f)
      rw [ih (Gate.seq Gate.I (gt m)) (Gate.applyNat seed f)]
      rfl

/-- ★★★★★★ **COMPUTE THEN UNCOMPUTE.**  An ASCENDING run of a family followed by the DESCENDING
run of the SAME family is the identity, provided each cell is an involution.

⚠⚠ THIS IS THE SHAPE OF EVERY ANCILLA RESTORATION IN THE CORPUS — `qclaPRounds` /
`qclaPRoundsInv`, `qclaCompute` / `qclaComputeInv`, `powerProduct` / `powerProductRelease`.  It is
NOT the statement that the two trees are inverse GATES: it is about `applyNat`, where an
involution's two applications cancel and `Gate.I` disappears.  A `gateCom`-level equality would be
false, because the two trees are different TERMS.

★ The cells' involutivity is a HYPOTHESIS, not a consequence: a `ccxLevel` is an involution only
when its controls are off its own target band, which is a layout fact its caller must supply. -/
theorem downGate_ascGate_cancel (L : Nat → Gate)
    (hinv : ∀ (k : Nat) (f : BasisFn), Gate.applyNat (L k) (Gate.applyNat (L k) f) = f) :
    ∀ (m : Nat) (f : BasisFn),
      Gate.applyNat (downGate L Gate.I m) (Gate.applyNat (ascGate L m) f) = f := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ M ih =>
      intro f
      rw [applyNat_ascGate_succ]
      show Gate.applyNat (downGate L (Gate.seq Gate.I (L M)) M) _ = _
      rw [applyNat_downGate_seed L M (Gate.seq Gate.I (L M))]
      show Gate.applyNat (downGate L Gate.I M)
          (Gate.applyNat (L M) (Gate.applyNat (L M) (Gate.applyNat (ascGate L M) f))) = _
      rw [hinv M, ih f]

/-- ⚠⚠ ANTI-VACUITY, AND IT CHECKS THE THING THAT COULD BE WRONG: the two trees are DIFFERENT
    TERMS, so the cancellation is not a restatement of `rfl`. -/
theorem downGate_ascGate_cancel_is_not_rfl :
    downGate (fun k => Gate.X k) Gate.I 2 ≠ ascGate (fun k => Gate.X k) 2 := by decide

/-- ★★★★★★ **A FRAME CARRIES THROUGH A DESCENDING TREE.**  If every cell preserves a relation
between two states, so does the whole tree.

⚠⚠ **THIS IS THE LEMMA A COMPUTE/UNCOMPUTE PAIR NEEDS AND `downGate_ascGate_cancel` DOES NOT
SUPPLY.**  That one restores the ancilla from the state the FORWARD pass left.  In a real gadget
something else runs in between — `qclaCarry`'s G and C rounds — and the uncompute's input only
AGREES with that state on the bands it reads, without being equal to it.  Turning agreement-before
into agreement-after is exactly this induction, and nothing weaker will do.

★ `P` is arbitrary: the caller supplies "these two states agree on the wires this tree reads and
writes", which is a statement about ITS layout and not about `Gate`. -/
theorem downGate_frame {P : BasisFn → BasisFn → Prop} (L : Nat → Gate)
    (hL : ∀ (k : Nat) (f g : BasisFn), P f g →
      P (Gate.applyNat (L k) f) (Gate.applyNat (L k) g)) :
    ∀ (m : Nat) (seed : Gate),
      (∀ f g : BasisFn, P f g → P (Gate.applyNat seed f) (Gate.applyNat seed g)) →
      ∀ f g : BasisFn, P f g →
        P (Gate.applyNat (downGate L seed m) f) (Gate.applyNat (downGate L seed m) g) := by
  intro m
  induction m with
  | zero => intro seed hs f g h; exact hs f g h
  | succ M ih =>
      intro seed hs f g h
      show P (Gate.applyNat (downGate L (Gate.seq seed (L M)) M) f) _
      exact ih (Gate.seq seed (L M)) (fun a b hab => hL M _ _ (hs a b hab)) f g h

/-- ⚠ ANTI-VACUITY: the frame rule fires on a real tree and a real relation — two states that agree
    at wire `0` still agree there after two `X`s on wire `1`. -/
theorem downGate_frame_is_satisfiable (f g : BasisFn) (h : f 0 = g 0) :
    Gate.applyNat (downGate (fun _ => Gate.X 1) Gate.I 2) f 0
      = Gate.applyNat (downGate (fun _ => Gate.X 1) Gate.I 2) g 0 :=
  downGate_frame (P := fun a b => a 0 = b 0) (fun _ => Gate.X 1)
    (fun _ a b hab => by
      show update a 1 _ 0 = update b 1 _ 0
      rw [update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by omega)]
      exact hab)
    2 Gate.I (fun _ _ hab => hab) f g h

/-- ★★★★★ **A DESCENDING TREE LEAVES ALONE WHAT EVERY CELL LEAVES ALONE.**  The `_off` companion
of `downGate_frame`, and the same seed-generalising induction. -/
theorem downGate_off (L : Nat → Gate) (w : Nat)
    (hL : ∀ (k : Nat) (f : BasisFn), Gate.applyNat (L k) f w = f w) :
    ∀ (m : Nat) (seed : Gate), (∀ f : BasisFn, Gate.applyNat seed f w = f w) →
      ∀ f : BasisFn, Gate.applyNat (downGate L seed m) f w = f w := by
  intro m
  induction m with
  | zero => intro seed hs f; exact hs f
  | succ M ih =>
      intro seed hs f
      show Gate.applyNat (downGate L (Gate.seq seed (L M)) M) f w = f w
      exact ih (Gate.seq seed (L M)) (fun a => by
        show Gate.applyNat (L M) (Gate.applyNat seed a) w = a w
        rw [hL M, hs a]) f

/-- ★★★★★★ **UNCOMPUTE THEN COMPUTE** — the other direction of `downGate_ascGate_cancel`.

⚠⚠ IT IS A SEPARATE INDUCTION, not a corollary.  `downGate`'s recursion absorbs a cell into the
SEED and `ascGate`'s appends one to the TAIL, so the two orders peel at opposite ends and neither
statement follows from the other by symmetry.  ★ `CainXu2026.prog`'s `qclaCarryInv` needs
exactly this arm: it runs `P ; C⁻¹ ; G⁻¹ ; P⁻¹` after `qclaCarry`'s `P ; G ; C ; P⁻¹`, so the
middle join is a DESCENDING pass followed by the matching ASCENDING one. -/
theorem ascGate_downGate_cancel (L : Nat → Gate)
    (hinv : ∀ (k : Nat) (f : BasisFn), Gate.applyNat (L k) (Gate.applyNat (L k) f) = f) :
    ∀ (m : Nat) (f : BasisFn),
      Gate.applyNat (ascGate L m) (Gate.applyNat (downGate L Gate.I m) f) = f := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ M ih =>
      intro f
      have hd : Gate.applyNat (downGate L Gate.I (M + 1)) f
          = Gate.applyNat (downGate L Gate.I M) (Gate.applyNat (L M) f) := by
        show Gate.applyNat (downGate L (Gate.seq Gate.I (L M)) M) f = _
        rw [applyNat_downGate_seed L M (Gate.seq Gate.I (L M))]
        rfl
      rw [hd, applyNat_ascGate_succ, ih (Gate.applyNat (L M) f), hinv M]

/-! ### §12b″ ★★★★★★ `Gate.WellTyped` FOR THE THREE LOOP TREES — the fact §12c asks for, and the
one none of the three shapes shipped

⚠⚠ §12b gave every loop shape its LOWERING and none of them its `WellTyped`, yet §12c takes
`Gate.WellTyped dim G` as a hypothesis — so every loop-shaped row had to rebuild the same induction
by hand, from the same premise (`each CELL is well typed, and `dim` is positive`).  Three shapes,
three inductions, all mechanical; here once.

★ The premise is per-CELL and BOUNDED (`∀ k < n`), never `∀ k` — a cell above the trip count is
never built, and demanding it would be an unsatisfiable hypothesis of exactly the kind
`unsatisfiable-hypothesis-passes-every-gate` warns about. -/

theorem ascGate_wellTyped {dim : Nat} (gt : Nat → Gate) (h0 : 0 < dim) :
    ∀ n, (∀ k, k < n → Gate.WellTyped dim (gt k)) → Gate.WellTyped dim (ascGate gt n) := by
  intro n
  induction n with
  | zero => intro _; exact h0
  | succ m ih => intro h; exact ⟨ih (fun k hk => h k (by omega)), h m (by omega)⟩

/-! ### §12b‴ ★★★★★★ **PEELING THE LAST CELL OFF A `downGate`**

★★ WHY THIS IS NEEDED.  `downGate` accumulates into a SEED (`downGate gt (seq seed (gt n)) n`),
but the legacy descending chains recurse on the SUFFIX INDEX instead —
`cuccaro_maj_chain_inv (n+1) q = seq (cuccaro_maj_chain_inv n (q+2)) (MAJ_inv q …)`
(`CuccaroSQIRStyle.lean:65`).  The two are the same tree and the induction cannot see it: the
legacy's hypothesis is about a SHIFTED CELL MAP, the fold's is about a bigger seed.

★ This lemma is the join: it re-expresses one `downGate` step as *the shifted map, then cell 0*,
which is exactly the legacy's shape.  Proved by induction on `n` generalising the SEED — with the
seed fixed the step does not go through, because the recursive call changes it. -/
theorem downGate_peel (gt : Nat → Gate) :
    ∀ (n : Nat) (seed : Gate),
      downGate gt seed (n+1) = Gate.seq (downGate (fun k => gt (k+1)) seed n) (gt 0) := by
  intro n
  induction n with
  | zero => intro seed; rfl
  | succ m ih =>
      intro seed
      show downGate gt (Gate.seq seed (gt (m+1))) (m+1) = _
      rw [ih (Gate.seq seed (gt (m+1)))]
      rfl

/-- ⚠⚠ ANTI-VACUITY: the peel COMPUTES on a real three-cell tree, and the two sides are the SAME
    tree written two ways — not two names for `Gate.I`. -/
theorem downGate_peel_is_satisfiable :
    downGate (fun k => Gate.X k) Gate.I 3
      = Gate.seq (downGate (fun k => Gate.X (k+1)) Gate.I 2) (Gate.X 0) :=
  downGate_peel (fun k => Gate.X k) 2 Gate.I

theorem downGate_wellTyped {dim : Nat} (gt : Nat → Gate) :
    ∀ (n : Nat) (seed : Gate), Gate.WellTyped dim seed →
      (∀ k, k < n → Gate.WellTyped dim (gt k)) →
      Gate.WellTyped dim (downGate gt seed n) := by
  intro n
  induction n with
  | zero => intro seed hs _; exact hs
  | succ m ih =>
      intro seed hs h
      exact ih (Gate.seq seed (gt m)) ⟨hs, h m (by omega)⟩ (fun k hk => h k (by omega))

theorem headGate_wellTyped {dim : Nat} (h0 : 0 < dim) :
    ∀ (n : Nat) (gt : Nat → Gate), (∀ k, k < n → Gate.WellTyped dim (gt k)) →
      Gate.WellTyped dim (headGate gt n) := by
  intro n
  induction n with
  | zero => intro _ _; exact h0
  | succ m ih =>
      intro gt h
      exact ⟨h 0 (by omega), ih (fun k => gt (k+1)) (fun k hk => h (k+1) (by omega))⟩

/-- ⚠⚠ ANTI-VACUITY for §12b″: the premise is INHABITED and the conclusion computes — two real
    `X` cells on two wires really are well typed. -/
theorem ascGate_wellTyped_is_satisfiable :
    Gate.WellTyped 3 (ascGate (fun k => Gate.X k) 2) :=
  ascGate_wellTyped (fun k => Gate.X k) (by omega) 2 (fun k hk => by
    show k < 3; omega)

/-- ⚠⚠ ANTI-VACUITY for §12: `Gate.WellTyped` is INHABITED at a real tree and the rule computes —
    a `CX 0 1` on two wires relabels exactly as `c_eval_cx_basis` says.
    ★ The load-bearing consumer is `CorpusShor`'s `cuccaro_meets_the_corpus_rail`, where the
    hypothesis is discharged for the whole Cuccaro adder. -/
theorem c_eval_gateCom_is_satisfiable (dim : Nat) (h : 1 < dim) (f : BasisFn) :
    c_eval (gateCom dim (Gate.CX 0 1)) (pureOf dim f)
      = pureOf dim (update f 1 (xor (f 1) (f 0))) :=
  c_eval_gateCom (Gate.CX 0 1) ⟨by omega, h, by omega⟩ f

/-! ### §12c ★★★★★★ **THE TRANSPLANT DRIVER** — a reused row owes exactly TWO facts

★ §4 removed the MATRIX boilerplate, §9d the BINDER+BAND boilerplate for one shape, §12 the
SEMANTICS of a `Gate`-level reuse.  This packages what is left: give the `Gate`, the two writer
pins, `Gate.WellTyped`, and the ENCODING the old proof is stated over, and the row reduces to

    (A)  basisOf de fuel c' pre (fun _ => false) = enc c'          the ENCODING BRIDGE
    (B)  ∀ p ∈ writerCells de fuel c' post,
           p.1 < dim ∧ Gate.applyNat G (enc c') p.1 = p.2          the OLD THEOREM, per cell

under the block's own binders, and nothing else.  (A) is the only genuinely new work; (B) is the
prior theorem read bitwise.  Validated by refolding `CorpusShor.majChainInv_correct`.

⚠ **`enc` IS THE STATE THE GADGET'S CIRCUIT IS APPLIED TO, NOT THE PIPELINE'S INPUT.**  For a
mid-pipeline gadget like `majChainInv` the `assumes` is the MID state, so
`enc = Gate.applyNat cuccaro_maj_chain (cuccaro_input_F …)`.  Getting this wrong is the first thing
that goes wrong, and it type-errors rather than misleading — but the error is large.

⚠ Write `enc` as a function of the CONTEXT (the binder values live there), normalise it once with
`have henc : … cc = … := by simp only [valN_toN …]`, and `rw [henc]` **inside each branch**:
`underBinders … []` is only DEFEQ to its body, so a rewrite before the `refine ⟨_,_⟩` finds nothing.

★ The full recipe, including what "not cheating" means, is
`FormalRV/QParamSpec/QParam/TRANSPLANT.md`. -/

/-- ★★★★★★ **THE TRANSPLANT DRIVER.**  A row that reuses an already-proved `Gate`-level theorem
    owes exactly TWO facts, and this says so. -/
theorem specTriple_of_gate_transplant
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (G : Gate) (pre post : Writer) (enc : Ctx → BasisFn)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpre : isBasisWriter pre = true) (hpost : isBasisWriter post = true)
    (hwt : Gate.WellTyped dim G)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        basisOf de fuel c' pre (fun _ => false) = enc c'
        ∧ ∀ p ∈ writerCells de fuel c' post,
            p.1 < dim ∧ Gate.applyNat G (enc c') p.1 = p.2)) :
    specTriple b de fuel c dim (gateCom dim G) := by
  refine specTriple_of_basis_relabel b de fuel c dim (gateCom dim G) pre post
    (fun c' => Gate.applyNat G (enc c')) hA hE hpre hpost ?_
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' h
  exact ⟨h.2, by rw [h.1]; exact c_eval_gateCom G hwt (enc c')⟩


/-! ### §12d ★★★★★★ **THE LOCALITY OF A `Gate`** — what lets a COMPOSITE row exist

⚠ The prior design's theorems are stated at ONE encoding (`cuccaro_input_F q_start false a b`),
which is `false` on every wire outside the block.  A composite gadget's `assumes` is NOT: `condAdd`
carries a `flag` qubit that the block never touches but the state must remember.  `Gate.applyNat_congr`
(`Adder/Gidney.lean`) needs agreement on ALL of `[0, dim)`, so it cannot bridge that gap — the two
states differ exactly at `flag`.

★ What closes it is INTERVAL locality: a gate all of whose indices lie in `[lo, hi)` (a) leaves every
wire outside that window alone, and (b) computes the same thing inside it from any two states that
agree inside it.  Together those give `applyNat_update_out`: **an off-block wire passes straight
through, and its value cannot change what the block computes.**  Every remaining composite row in
the corpus is blocked on exactly this fact. -/

def gWithin (lo hi : Nat) : Gate → Prop
  | .I         => True
  | .X q       => lo ≤ q ∧ q < hi
  | .CX c t    => (lo ≤ c ∧ c < hi) ∧ (lo ≤ t ∧ t < hi)
  | .CCX a b c => (lo ≤ a ∧ a < hi) ∧ (lo ≤ b ∧ b < hi) ∧ (lo ≤ c ∧ c < hi)
  | .seq g h   => gWithin lo hi g ∧ gWithin lo hi h

theorem gWithin_mono {lo hi lo' hi' : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    ∀ g : Gate, gWithin lo hi g → gWithin lo' hi' g := by
  intro g
  induction g with
  | I => intro _; trivial
  | X q => intro h; obtain ⟨u1, u2⟩ := h; exact ⟨by omega, by omega⟩
  | CX c t =>
      intro h; obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := h
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  | CCX a b c =>
      intro h; obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩, ⟨u5, u6⟩⟩ := h
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  | seq g h ihg ihh => intro hs; exact ⟨ihg hs.1, ihh hs.2⟩

theorem applyNat_frame_out (lo hi : Nat) : ∀ g : Gate, gWithin lo hi g →
    ∀ (f : Nat → Bool) (q : Nat), (q < lo ∨ hi ≤ q) → Gate.applyNat g f q = f q := by
  intro g
  induction g with
  | I => intro _ f q _; rfl
  | X p =>
      intro hw f q hq
      obtain ⟨u1, u2⟩ := hw
      show update f p (!f p) q = f q
      exact update_neq _ _ _ _ (by omega)
  | CX c t =>
      intro hw f q hq
      obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := hw
      show update f t (xor (f t) (f c)) q = f q
      exact update_neq _ _ _ _ (by omega)
  | CCX a b c =>
      intro hw f q hq
      obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩, ⟨u5, u6⟩⟩ := hw
      show update f c (xor (f c) (f a && f b)) q = f q
      exact update_neq _ _ _ _ (by omega)
  | seq g h ihg ihh =>
      intro hw f q hq
      show Gate.applyNat h (Gate.applyNat g f) q = f q
      rw [ihh hw.2 _ q hq, ihg hw.1 f q hq]

theorem applyNat_congr_within (lo hi : Nat) : ∀ g : Gate, gWithin lo hi g →
    ∀ (f f' : Nat → Bool), (∀ q, lo ≤ q → q < hi → f q = f' q) →
      ∀ q, lo ≤ q → q < hi → Gate.applyNat g f q = Gate.applyNat g f' q := by
  intro g
  induction g with
  | I => intro _ f f' hff q h1 h2; exact hff q h1 h2
  | X p =>
      intro hw f f' hff q h1 h2
      show update f p (!f p) q = update f' p (!f' p) q
      by_cases hqp : q = p
      · rw [hqp, update_eq, update_eq, hff p hw.1 hw.2]
      · rw [update_neq _ _ _ _ hqp, update_neq _ _ _ _ hqp]; exact hff q h1 h2
  | CX c t =>
      intro hw f f' hff q h1 h2
      show update f t (xor (f t) (f c)) q = update f' t (xor (f' t) (f' c)) q
      by_cases hqt : q = t
      · rw [hqt, update_eq, update_eq, hff t hw.2.1 hw.2.2, hff c hw.1.1 hw.1.2]
      · rw [update_neq _ _ _ _ hqt, update_neq _ _ _ _ hqt]; exact hff q h1 h2
  | CCX a b c =>
      intro hw f f' hff q h1 h2
      show update f c (xor (f c) (f a && f b)) q
        = update f' c (xor (f' c) (f' a && f' b)) q
      by_cases hqc : q = c
      · rw [hqc, update_eq, update_eq, hff c hw.2.2.1 hw.2.2.2,
            hff a hw.1.1 hw.1.2, hff b hw.2.1.1 hw.2.1.2]
      · rw [update_neq _ _ _ _ hqc, update_neq _ _ _ _ hqc]; exact hff q h1 h2
  | seq g h ihg ihh =>
      intro hw f f' hff q h1 h2
      show Gate.applyNat h (Gate.applyNat g f) q = Gate.applyNat h (Gate.applyNat g f') q
      exact ihh hw.2 _ _ (fun w hw1 hw2 => ihg hw.1 f f' hff w hw1 hw2) q h1 h2

/-- ★★★★★★ **AN OFF-BLOCK WIRE PASSES STRAIGHT THROUGH.** -/
theorem applyNat_update_out (lo hi : Nat) (g : Gate) (hg : gWithin lo hi g)
    (f : Nat → Bool) (w : Nat) (b : Bool) (hw : w < lo ∨ hi ≤ w) :
    Gate.applyNat g (update f w b) = update (Gate.applyNat g f) w b := by
  funext q
  by_cases hqw : q = w
  · subst hqw
    rw [applyNat_frame_out lo hi g hg _ q hw, update_eq, update_eq]
  · rw [update_neq _ _ _ _ hqw]
    by_cases hin : lo ≤ q ∧ q < hi
    · exact applyNat_congr_within lo hi g hg _ f
        (fun x _ _ => update_neq _ _ _ _ (by omega)) q hin.1 hin.2
    · rw [applyNat_frame_out lo hi g hg _ q (by omega),
          applyNat_frame_out lo hi g hg f q (by omega)]
      exact update_neq _ _ _ _ hqw

/-! ### §12g ★★★★★★ THE **VALUE-BAND STABILISATION** DRIVER — `ensures {{ |u⟩_band }}` at a
MEASURING block

⚠⚠ **NEITHER EXISTING WRITER-ARM DRIVER REACHES THIS SHAPE.**
  * §4 `specTriple_of_basis_relabel` and §12c `specTriple_of_gate_transplant` route through
    `Gate.applyNat`, so they need a body of `X`/`CX`/`CCX` and cannot see a `measure`;
  * `Meaning.satisfiesWriter_ketConst_of_support` — the route Shor §17's `measurePhase` and this
    corpus's `mzDescending` take — fixes ONE bit for the whole band, which is exactly right for
    `ensures {{ |0⟩_band }}` and useless for `|u⟩_band` at a SYMBOLIC `u`.

★ SIBLING, AND WHY THIS IS NOT A SECOND COPY OF IT: `FormalRV.Examples.MeasAdder.specTriple_of_basis_support`
takes an ARBITRARY `post` but asks for the whole BAND PRODUCT `Writer.proj … * σ = σ` already
assembled.  A lane that measures produces its facts ONE WIRE AT A TIME, so it would still owe the
`foldl` that turns the per-cell facts into that product.  This driver takes the per-cell form and
does the assembly once, in `satisfiesWriter_ketE_of_support`.

⚠ NO PURITY HYPOTHESIS IS NEEDED: `outer_conjTranspose` is about any `v * vᴴ`, so `pre` may be any
writer whatsoever — only `post` has to be a `ketE`. -/
theorem specTriple_of_ketE_stabilises
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Writer) (ve : SExpr) (band : Band)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w (.ketE ve band) })
    (hrun : underBinders de fuel b.binders c (fun c' =>
      ∀ p ∈ (band.wires de fuel c').zipIdx,
        BaseUCom.proj p.1 dim (Nat.testBit (toN (SExpr.evalF de fuel c' ve)) p.2)
            * c_eval C (Ket.toVec de fuel c' dim (.w pre)
                * (Ket.toVec de fuel c' dim (.w pre))ᴴ)
          = c_eval C (Ket.toVec de fuel c' dim (.w pre)
                * (Ket.toVec de fuel c' dim (.w pre))ᴴ))) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  show satisfiesWriter de fuel c' dim (.ketE ve band) (c_eval C _)
  exact satisfiesWriter_ketE_of_support de fuel c' dim band ve C _
    (outer_conjTranspose _) hc'

/-! ## §13 ★★★★★★ THE COMPOSITION RULE — `a ⨾ b` on the BASIS rail

★ The composable unit is NOT `specTriple` — a triple is about ONE block's `assumes`/`ensures` and a
composite's mid-state is named by neither.  The composable unit is the BASIS ACTION
`∀ f, c_eval C (pureOf dim f) = pureOf dim (a f)`, and this is the only rule needed to chain them.
§12's `c_eval_gateCom` and §5's `c_eval_loop_basis` both produce exactly that shape, so a
`gadget; gadget; gadget` body composes with two applications of this and no new semantics. -/

theorem c_eval_useq_basis {dim : Nat} (C1 C2 : BaseCom dim) (a1 a2 : BasisFn → BasisFn)
    (h1 : ∀ f, c_eval C1 (pureOf dim f) = pureOf dim (a1 f))
    (h2 : ∀ f, c_eval C2 (pureOf dim f) = pureOf dim (a2 f))
    (f : BasisFn) :
    c_eval (Com.useq C1 C2) (pureOf dim f) = pureOf dim (a2 (a1 f)) := by
  rw [c_eval_useq, h1, h2]


/-- ★★★★★ **A `⨾` LOWERS TO A `useq`** — the structural half of §13.  `c_eval_useq_basis` composes
    the SEMANTICS; this composes the LOWERING, and a `k`-statement gadget body needs exactly `k-1`
    of it.  ⚠ `Circ.toBaseCom` is an `Option`, so the two halves cannot simply be juxtaposed: the
    `some`-ness has to be carried, which is what makes this a lemma rather than a rewrite.

    ⚠⚠ **THIS COPY IS DELIBERATE — DO NOT "CONSOLIDATE" IT BY IMPORTING THE OTHER ONE.**
    `GE2021/IdealQFT/PinnedSeam.lean:248` and `GE2021/IdealQFT/CertInstances.lean:273` hold the
    same lemma with the same proof.  Neither imports `QParamSpec`, and importing either here would
    drag the whole GE2021 IdealQFT chain into the corpus rail — a dependency the rail must not have.
    (Those two DO duplicate each other, in the same directory; that one is a real defect, in that
    lane, not this one.) -/
theorem toBaseCom_seq {dim : Nat} (aenv : ArrEnv) (venv : List (String × Nat)) (off : Nat)
    (a b : Circ) (x y : BaseCom dim)
    (ha : a.toBaseCom aenv dim venv off = some x)
    (hb : b.toBaseCom aenv dim venv off = some y) :
    (Circ.seq a b).toBaseCom aenv dim venv off = some (Com.useq x y) := by
  show (match a.toBaseCom aenv dim venv off, b.toBaseCom aenv dim venv off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [ha, hb]

/-! ### ★★★★ reading a `ketConst` BAND

⚠ §6's `foldl_setAt_*` are about `List (Nat × Bool)` — the shape `writerCells` produces.  `basisOf`'s
`.ketConst` arm folds over a bare `List Nat` instead, and no lemma covered it, which is why the
first row whose `assumes` writes `|0⟩` over a BAND (`condAdd`) had nothing to read it with. -/

/-- a `ketConst` band leaves a wire it does not name alone. -/
theorem foldl_setAtC_notMem (bit : Bool) :
    ∀ (ws : List Nat) (f : BasisFn) (w : Nat), (∀ q ∈ ws, q ≠ w) →
      (ws.foldl (fun g q => setAt g q bit) f) w = f w := by
  intro ws
  induction ws with
  | nil => intro f w _; rfl
  | cons a ws ih =>
      intro f w h
      show (ws.foldl _ (setAt f a bit)) w = f w
      rw [ih (setAt f a bit) w (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      have hne : w ≠ a := fun hh => (h a (by simp)) hh.symm
      simp [setAt, hne]

/-- …and writes `bit` on one it does. -/
theorem foldl_setAtC_mem (bit : Bool) :
    ∀ (ws : List Nat) (f : BasisFn) (w : Nat), w ∈ ws →
      (ws.foldl (fun g q => setAt g q bit) f) w = bit := by
  intro ws
  induction ws with
  | nil => intro _ w h; cases h
  | cons a ws ih =>
      intro f w h
      show (ws.foldl _ (setAt f a bit)) w = bit
      by_cases hlater : w ∈ ws
      · exact ih (setAt f a bit) w hlater
      · have hwa : w = a := by
          rcases List.mem_cons.mp h with rfl | h' 
          · rfl
          · exact absurd h' hlater
        rw [foldl_setAtC_notMem bit ws (setAt f a bit) w (fun q hq hqw => hlater (hqw ▸ hq)),
            hwa]
        simp [setAt]

/-! ### §11b ★★★★★★ **A `ketConst` BAND OVER WIRES THAT ALREADY HOLD THAT BIT IS A NO-OP**

★★ WHY THIS IS A RAIL LEMMA AND NOT A ROW STEP.  A spec that borrows a clean ancilla writes it
twice — `⊗ |0⟩_q[flag]` in BOTH `assumes` and `ensures` — while the prior design's encoding function
(`adder_input_F` and friends) already returns `false` there.  So the corpus writer has one MORE
tensor factor than the legacy state has content, and every such row hits the same obstruction:
an `n`-band bridge where the legacy supplies an `(n-1)`-band fact.

Without this, `maModAddConst` would need its four-band `basisOf` proof written out where
`gidAdder`'s three-band one already exists — a second rail for one wire.  With it, the flag factor
peels off and the row reduces to the bridge that is already proved.

★ The content is exactly "setting a bit that is already set changes nothing", lifted through the
`foldl`.  `basisOf` applies the RIGHT writer LAST (`QParamMeaning.lean:92`), so the peeled factor
is the OUTERMOST one — which is where a borrowed ancilla is always written. -/

theorem basisOf_ketConst_of_agrees (de : DefEnv) (fuel : Nat) (c : Ctx)
    (bit : Bool) (b : Band) (g : BasisFn)
    (hagree : ∀ w ∈ b.wires de fuel c, g w = bit) :
    basisOf de fuel c (.ketConst bit b) g = g := by
  funext w
  show (b.wires de fuel c).foldl (fun g w => setAt g w bit) g w = g w
  by_cases hw : w ∈ b.wires de fuel c
  · rw [foldl_setAtC_mem bit _ g w hw]
    exact (hagree w hw).symm
  · exact foldl_setAtC_notMem bit _ g w (fun q hq hqw => hw (hqw ▸ hq))

/-- ★★ …hence the whole tensor peels: a trailing clean-ancilla factor drops out of the bridge. -/
theorem basisOf_tensor_ketConst_of_agrees (de : DefEnv) (fuel : Nat) (c : Ctx)
    (W : Writer) (bit : Bool) (b : Band) (f : BasisFn)
    (hagree : ∀ w ∈ b.wires de fuel c, basisOf de fuel c W f w = bit) :
    basisOf de fuel c (.tensor W (.ketConst bit b)) f = basisOf de fuel c W f :=
  basisOf_ketConst_of_agrees de fuel c bit b _ hagree

/-- ⚠⚠ ANTI-VACUITY.  The hypothesis is SATISFIABLE at a real band: a one-wire band over a
    function that is already `false` there.  Without this the two lemmas above could be discharging
    an empty premise and no row would ever notice. -/
theorem basisOf_ketConst_of_agrees_is_satisfiable :
    basisOf [] 0 (default : Ctx) (.ketConst false (Band.one Space.q (SExpr.lit 0)))
      (fun _ => false) = (fun _ => false) :=
  basisOf_ketConst_of_agrees [] 0 default false _ _ (fun _ _ => rfl)

/-- ⚠⚠ …AND THE WITNESS'S BAND IS NOT EMPTY — it is exactly `[0]`, ONE wire.

★ This second check is the one that matters.  `basisOf_ketConst_of_agrees`'s hypothesis is
`∀ w ∈ b.wires …`, which is VACUOUSLY TRUE over an empty band — so a "satisfiability witness" built
on a band that happens to evaluate to `[]` would prove nothing at all, and would look exactly like
a real one.  Pinning the wire list is what makes the witness above load-bearing.

⚠ `rfl` CANNOT DO THIS, at any fuel: `Band.wires` goes through `toN` on a `ℂ`, which is
NONCOMPUTABLE.  The working idiom is the `simp` set at line 247 — and a `Band.one`, which is also
the right shape, since a borrowed flag ancilla IS a single wire. -/
theorem basisOf_ketConst_witness_band_is_one_wire :
    Band.wires [] 0 (default : Ctx) (Band.one Space.q (SExpr.lit 0)) = [0] := by
  simp [Band.wires, toN, toI, SExpr.evalF]

/-! ### §11c ★★★★★★ **`setAt` IS `update`** — the corpus's write and the prior design's, identified

⚠⚠ THEY ARE NOT THE SAME FUNCTION.  `setAt f w b = fun k => if k == w then b else f k`
(`QParamAst.lean:52`, a **`Bool` `==`**) and `update f c v = fun i => if i = c then v else f i`
(`Core/QuantumLib.lean:619`, a **`Prop` `=`**, matching SQIR's).  They are propositionally equal and
NOT definitionally so — `rfl` will not close it, which is exactly the kind of near-miss that looks
like it should already work.

★ EVERY CONTROLLED ROW NEEDS THIS.  The prior design states its controlled theorems over
`update (adder_input_F …) controlIdx controlBit` (e.g. `controlledModAddConstGate_correct`,
`MultiplierStepBaseCases.lean:241`), while a corpus `ketE` band over a one-wire band writes with
`setAt`.  Without this bridge the two sides never meet, however right both are. -/

theorem setAt_eq_update (f : BasisFn) (w : Nat) (b : Bool) : setAt f w b = update f w b := by
  funext k
  show (if (k == w) = true then b else f k) = (if k = w then b else f k)
  by_cases h : k = w
  · rw [if_pos h, if_pos (by simp [h])]
  · rw [if_neg h, if_neg (by simpa using h)]

-- ⚠ I WROTE A SECOND `writeBits_one` HERE AND DELETED IT: `writeBits_one` ALREADY EXISTS at
--   Rail:1187, with the same statement AND the same observation in its docstring.  Search the rail
--   before adding to it — `search-for-the-parametric-calculus-before-hand-rolling`.

/-- ⚠⚠ ANTI-VACUITY: the bridge COMPUTES, and on a wire that is actually written. -/
theorem setAt_eq_update_is_satisfiable :
    setAt (fun _ => false) 3 true 3 = true ∧ update (fun _ => false) 3 true 3 = true :=
  ⟨rfl, rfl⟩

/-! ### ★★★★ two more arms of the calculus

⚠ `valN_iteCmp_eq` was the only comparison arm, and `Shor`'s `cmpGE` tests with `≤`.
`cmpHolds .le` compares the REAL PARTS in ℂ, and `Nat.cast_le` is what makes that the same test as
the ℕ one — the same bridge `_eq` needs from `Nat.cast_inj`.  Adding the arm is EXTENDING THE
CALCULUS, not adding spec syntax: `≤` was already in the grammar and already parsed. -/

theorem valN_iteCmp_le (de : DefEnv) (fuel : Nat) (c : Ctx) (l r a b : SExpr) (x y n : Nat)
    (hl : SExpr.evalF de fuel c l = (x : ℂ)) (hr : SExpr.evalF de fuel c r = (y : ℂ))
    (hthen : x ≤ y → SExpr.evalF de fuel c a = (n : ℂ))
    (helse : ¬ x ≤ y → SExpr.evalF de fuel c b = (n : ℂ)) :
    SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.le l r a b) = (n : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.le l r a b)
      = if cmpHolds CmpOp.le (SExpr.evalF de fuel c l) (SExpr.evalF de fuel c r)
        then SExpr.evalF de fuel c a else SExpr.evalF de fuel c b := by
    conv_lhs => rw [SExpr.evalF]
  have hc : cmpHolds CmpOp.le ((x : Nat) : ℂ) ((y : Nat) : ℂ) = decide (x ≤ y) := by
    simp [cmpHolds]
  rw [hstep, hl, hr, hc]
  by_cases h : x ≤ y
  · rw [if_pos (by simp [h])]; exact hthen h
  · rw [if_neg (by simp [h])]; exact helse h

/-- The strict-comparison (`.lt`) arm of the calculus, sibling of `valN_iteCmp_le`. -/
theorem valN_if_lt (de : DefEnv) (fuel : Nat) (c : Ctx) (l r a b : SExpr) (x y n : Nat)
    (hl : SExpr.evalF de fuel c l = (x : ℂ)) (hr : SExpr.evalF de fuel c r = (y : ℂ))
    (ha : x < y → SExpr.evalF de fuel c a = (n : ℂ))
    (hb : ¬ x < y → SExpr.evalF de fuel c b = (n : ℂ)) :
    SExpr.evalF de fuel c (.iteCmp .lt l r a b) = (n : ℂ) := by
  conv_lhs => rw [SExpr.evalF]
  rw [hl, hr]
  have hc : cmpHolds .lt (x : ℂ) (y : ℂ) = decide (x < y) := by
    simp [cmpHolds]
  rw [hc]
  by_cases h : x < y
  · rw [if_pos (by simp [h])]; exact ha h
  · rw [if_neg (by simp [h])]; exact hb h

theorem update_update (f : BasisFn) (w : Nat) (a b : Bool) :
    update (update f w a) w b = update f w b := by
  funext x
  by_cases hx : x = w
  · subst hx; rw [update_eq, update_eq]
  · rw [update_neq _ _ _ _ hx, update_neq _ _ _ _ hx, update_neq _ _ _ _ hx]

/-! ### §S ★★★★★★ THE SWAP CELL AND THE SWAP FOLD, over ARBITRARY WIRE MAPS

★ Three corpus rows are the same loop of three-CNOT swaps over DIFFERENT wire maps — `revRegSwap`
pairs `oA+r` with `oB+(n-1-r)`, `swapAccMult` pairs a STRIDED band with a CONTIGUOUS one.  So the
fold is stated once over two arbitrary maps `wa`, `wb`, with the only hypotheses being what the
`.prog`'s `requires` actually gives: each map INJECTIVE on `[0,n)` and the two ranges DISJOINT.

★ `swapFold_at` is the whole content: after all `n` cells, `wa r` holds what `wb r` held and vice
versa.  Its induction needs BOTH halves at once — proving the `wa` half alone leaves the `wb` half
unavailable at the step where the two wires exchange — which is why it returns a conjunction.

⚠ `swapFold_succ` exists because `List.range (m+1)` is NOT definitionally `List.range m ++ [m]`;
a `show`/`rfl` at the fold does not typecheck. -/

def swapAct (A B : Nat) (f : BasisFn) : BasisFn :=
  fun k => if k = A then f B else if k = B then f A else f k

theorem swapAct_at_A (A B : Nat) (f : BasisFn) : swapAct A B f A = f B := by
  unfold swapAct; rw [if_pos rfl]

theorem swapAct_at_B (A B : Nat) (f : BasisFn) (h : B ≠ A) : swapAct A B f B = f A := by
  unfold swapAct; rw [if_neg h, if_pos rfl]

theorem swapAct_off (A B : Nat) (f : BasisFn) (w : Nat) (h1 : w ≠ A) (h2 : w ≠ B) :
    swapAct A B f w = f w := by
  unfold swapAct; rw [if_neg h1, if_neg h2]

/-- ★★★★★ the three-CNOT cell IS the swap, on the basis rail. -/
theorem swapCell_basis (dim A B : Nat) (hAd : A < dim) (hBd : B < dim) (hne : A ≠ B)
    (f : BasisFn) :
    c_eval (Com.useq (Com.embedU (BaseUCom.CNOT A B))
             (Com.useq (Com.embedU (BaseUCom.CNOT B A)) (Com.embedU (BaseUCom.CNOT A B))))
        (pureOf dim f) = pureOf dim (swapAct A B f) := by
  refine c_eval_useq_basis _ _ (fun g => update g B (xor (g B) (g A)))
    (fun g => update (update g A (xor (g A) (g B))) B
        (xor ((update g A (xor (g A) (g B))) B) ((update g A (xor (g A) (g B))) A)))
    (fun g => c_eval_cx_basis dim A B hAd hBd hne g)
    (fun g => c_eval_useq_basis _ _ (fun h => update h A (xor (h A) (h B))) _
      (fun h => c_eval_cx_basis dim B A hBd hAd (Ne.symm hne) h)
      (fun h => c_eval_cx_basis dim A B hAd hBd hne h) g) f |>.trans ?_
  congr 1
  funext k
  simp only [swapAct, update]
  by_cases h0 : k = A <;> by_cases h1 : k = B <;>
    simp [h0, h1, hne, Ne.symm hne] <;> cases f A <;> cases f B <;> simp

/-! ### the FOLD, over arbitrary wire maps -/

def swapFold (wa wb : Nat → Nat) (k : Nat) (g : BasisFn) : BasisFn :=
  (List.range k).foldl (fun h r => swapAct (wa r) (wb r) h) g

theorem swapFold_succ (wa wb : Nat → Nat) (g : BasisFn) (m : Nat) :
    swapFold wa wb (m+1) g = swapAct (wa m) (wb m) (swapFold wa wb m g) := by
  unfold swapFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem swapFold_off (wa wb : Nat → Nat) (g : BasisFn) (w : Nat) :
    ∀ k, (∀ i, i < k → w ≠ wa i ∧ w ≠ wb i) → swapFold wa wb k g w = g w := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
      intro hw
      rw [swapFold_succ, swapAct_off _ _ _ w (hw m (by omega)).1 (hw m (by omega)).2]
      exact ih (fun i hi => hw i (by omega))

theorem swapFold_at (wa wb : Nat → Nat) (g : BasisFn) (n : Nat)
    (hwa : ∀ i j, i < n → j < n → wa i = wa j → i = j)
    (hwb : ∀ i j, i < n → j < n → wb i = wb j → i = j)
    (hab : ∀ i j, i < n → j < n → wa i ≠ wb j) :
    ∀ k, k ≤ n → ∀ r, r < k →
      swapFold wa wb k g (wa r) = g (wb r) ∧ swapFold wa wb k g (wb r) = g (wa r) := by
  intro k
  induction k with
  | zero => intro _ r hr; omega
  | succ m ih =>
      intro hm r hr
      have hstep := swapFold_succ wa wb g m
      by_cases hrm : r = m
      · subst hrm
        have hA : swapFold wa wb r g (wa r) = g (wa r) :=
          swapFold_off wa wb g _ r (fun i hi =>
            ⟨fun h => absurd (hwa r i (by omega) (by omega) h) (by omega),
             hab r i (by omega) (by omega)⟩)
        have hB : swapFold wa wb r g (wb r) = g (wb r) :=
          swapFold_off wa wb g _ r (fun i hi =>
            ⟨(hab i r (by omega) (by omega)).symm,
             fun h => absurd (hwb r i (by omega) (by omega) h) (by omega)⟩)
        refine ⟨?_, ?_⟩
        · rw [hstep, swapAct_at_A, hB]
        · rw [hstep, swapAct_at_B _ _ _ (hab r r (by omega) (by omega)).symm, hA]
      · have h1 : wa r ≠ wa m := fun h => hrm (hwa r m (by omega) (by omega) h)
        have h2 : wa r ≠ wb m := hab r m (by omega) (by omega)
        have h3 : wb r ≠ wa m := (hab m r (by omega) (by omega)).symm
        have h4 : wb r ≠ wb m := fun h => hrm (hwb r m (by omega) (by omega) h)
        obtain ⟨iha, ihb⟩ := ih (by omega) r (by omega)
        exact ⟨by rw [hstep, swapAct_off _ _ _ _ h1 h2, iha],
               by rw [hstep, swapAct_off _ _ _ _ h3 h4, ihb]⟩


/-! ## §14 ★★★★★★ **THE PHASE DRIVER** — a phase row is an EIGENVALUE claim, nothing more

§4 named this gap and left it open: a `.smul` row "lands in `specTriple`'s state-EQUALITY arm and
needs `toVec_smul`".  §11 then built `toVec_smul` — and NOTHING consumed it
(`a-green-module-can-be-dead-only-a-consumer-reveals-it`).  This section is the consumer, and it is
the whole of step 4 for a phase row exactly as §1 is for a basis row.

★ THE SHAPE.  `ensures {{ e * ket }}` is not a writer, so `Assertion.asWriter` gives `none` and the
obligation is the state EQUALITY `c_eval C ρin = toVec post * (toVec post)ᴴ`.  With `post = e * pre`
the right-hand side is `(e * conj e) • ρin` (§11 `toVec_smul`, then `smul_outer_product`), and the
left-hand side of a UNITARY channel on a pure state is `(U u)(U u)ᴴ`.  So the row reduces to

    **`U u = λ u`** — `u` is an EIGENVECTOR of the channel, with the parsed scalar as eigenvalue.

ONE hypothesis, no matrix algebra, and no `|λ| = 1` side condition: both sides carry the SAME
`λ * conj λ` factor, so it cancels formally rather than numerically.

⚠⚠ **AND THAT MAKES THE OBLIGATION STRICTLY WEAKER THAN THE SPEC TEXT READS.**  A density matrix
cannot see a global phase — `((-1)^v • u)((-1)^v • u)ᴴ = u uᴴ` — so `ensures {{ (-1)^v * … }}` and
`ensures {{ 1 * … }}` are *the same obligation*.  `toVec_outer_phase_blind` below PROVES that.

★ THAT IS WHY THIS DRIVER TAKES THE EIGENVECTOR FACT rather than the density equality it could have
got away with.  `U u = λ u` pins `λ` on the nose, so a row proved through here has really checked
its parsed scalar and the field is not silently discarded
(`parsed-then-discarded-field-is-a-defect-class`).  A row that only proved stabilisation would go
green while saying nothing about the sign the `.prog` wrote. -/

open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product smul_outer_product) in
/-- ★★★★★ **A SCALAR KET'S DENSITY IS `|scalar|²` TIMES THE KET'S DENSITY.**  §11's `toVec_smul`,
    pushed through the outer product — the form `specTriple`'s state-equality arm actually asks
    for. -/
theorem toVec_smul_outer (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (e : SExpr) (k : Ket) :
    Ket.toVec de fuel c dim (.smul e k) * (Ket.toVec de fuel c dim (.smul e k))ᴴ
      = ((SExpr.evalF de fuel c e) * star (SExpr.evalF de fuel c e)) •
          (Ket.toVec de fuel c dim k * (Ket.toVec de fuel c dim k)ᴴ) := by
  rw [toVec_smul, smul_outer_product]

/-- ⚠⚠ **THE PARSED SCALAR'S PHASE IS INVISIBLE TO THE OBLIGATION.**  Two `ensures` scalars of the
    same MODULUS denote the same right-hand side, so `specTriple` cannot tell them apart.  This is
    not a defect to fix — a global phase is genuinely unobservable — but it IS the reason
    `specTriple_of_phase_eigen` demands the eigenvector equation: the obligation alone would let a
    row claim any sign it liked. -/
theorem toVec_outer_phase_blind (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (k : Ket)
    (e e' : SExpr)
    (h : SExpr.evalF de fuel c e * star (SExpr.evalF de fuel c e)
       = SExpr.evalF de fuel c e' * star (SExpr.evalF de fuel c e')) :
    Ket.toVec de fuel c dim (.smul e k) * (Ket.toVec de fuel c dim (.smul e k))ᴴ
      = Ket.toVec de fuel c dim (.smul e' k) * (Ket.toVec de fuel c dim (.smul e' k))ᴴ := by
  rw [toVec_smul_outer, toVec_smul_outer, h]

open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product smul_outer_product) in
/-- ★★★★★★ **THE PHASE DRIVER.**  A row whose `ensures` is the `assumes` times a scalar reduces to
    ONE claim: the channel's unitary has that `assumes` state as an EIGENVECTOR, with the parsed
    scalar as its eigenvalue.  No matrix algebra survives into the row.

    ★ SCOPE.  `assumes` may be ANY ket — `|±⟩`, a Σ, a sum — because nothing here inspects it; the
    row supplies whatever `toVec` normalisation its own writer needs.  What is fixed is that
    `ensures` is `.smul e assumes`, which is the corpus's phase shape (`kickbackCX`, `djOracle`,
    `mcz`, `groverOracle`). -/
theorem specTriple_of_phase_eigen
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (U : BaseUCom dim)
    (pre : Ket) (e : SExpr)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := .smul e pre })
    (hrun : underBinders de fuel b.binders c (fun c' =>
        uc_eval U * Ket.toVec de fuel c' dim pre
          = (SExpr.evalF de fuel c' e) • Ket.toVec de fuel c' dim pre)) :
    specTriple b de fuel c dim (Com.embedU U) := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  -- ★ the `| none =>` arm is `satisfiesKetStab` (marginal on the wires the `ensures` NAMES), not a
  --   full `dim`-wide equality.  `satisfiesKetStab_of_eq` is the congruence that lets this proof —
  --   which produces the OLD equality verbatim — carry over unchanged beneath it.
  refine satisfiesKetStab_of_eq de fuel c' dim (.smul e pre) _ ?_
  show c_eval (Com.embedU U)
      (Ket.toVec de fuel c' dim pre * (Ket.toVec de fuel c' dim pre)ᴴ) = _
  rw [c_eval_embedU, conj_outer_product, hc', smul_outer_product, toVec_smul_outer]

open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product) in
/-- ★★★★★★ **THE GENERAL DRIVER — A ROW WHOSE `ensures` IS A KET IS A STATE MAP, NOTHING MORE.**

`specTriple_of_phase_eigen` takes a single `Com.embedU`; a corpus row almost never IS one.
`djOracle` lowers to a `foldl` of `useq` over `cskip`, and so do `dj`, `nparH`, `mcz` and
`groverOracle` — every loop does.  `comUnitary` extracts the composite unitary of a
measurement-free `BaseCom` and `c_eval_of_comUnitary`
(`Shor/ProgramAdapters/SignedCircBridge.lean:67`) says that extraction is FAITHFUL, so the whole
obligation becomes one equation between VECTORS:

    uc_eval U * toVec pre  =  toVec post

★ THIS SUBSUMES THE PHASE DRIVER.  At `post = .smul e pre` the right-hand side is
`evalF e • toVec pre` (§11 `toVec_smul`), which is exactly the eigenvector equation — so
`specTriple_of_phase_eigen_com` is now a two-line corollary and no longer carries its own proof.
It also covers the Σ rows, where `post` is not a scalar multiple of `pre` at all (`nparH`).

⚠ `0 < dim` is needed here and NOT in the `embedU` version, because `cskip`'s extracted unitary is
`SKIP` and `uc_eval SKIP = 1` only at a non-empty register. -/
theorem specTriple_of_conjugation
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (C : BaseCom dim) (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (hC : ∀ ρ, c_eval C ρ = M * ρ * Mᴴ)
    (pre post : Ket)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := post })
    (hpost : Assertion.asWriter { ket := post } = none)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        M * Ket.toVec de fuel c' dim pre = Ket.toVec de fuel c' dim post)) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  rw [hA, hE]
  simp only [hpost, Assertion.toVec]
  -- ★ same one-line repair as `specTriple_of_phase_eigen`: the corrected `| none =>` arm is a
  --   `satisfiesKetStab`, and `satisfiesKetStab_of_eq` accepts the equality this proof already had.
  refine satisfiesKetStab_of_eq de fuel c' dim post _ ?_
  rw [hC, conj_outer_product, hc']

/-- ★★★★★ …and the `comUnitary` form, for a row that has the extracted unitary rather than the
    conjugation.  ⚠ `0 < dim` enters HERE and not above, via `c_eval_of_comUnitary`. -/
theorem specTriple_of_state_map
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (hd : 0 < dim)
    (C : BaseCom dim) (U : BaseUCom dim) (hU : FormalRV.QParam.comUnitary C = some U)
    (pre post : Ket)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := post })
    (hpost : Assertion.asWriter { ket := post } = none)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        uc_eval U * Ket.toVec de fuel c' dim pre = Ket.toVec de fuel c' dim post)) :
    specTriple b de fuel c dim C :=
  specTriple_of_conjugation b de fuel c dim C (uc_eval U)
    (FormalRV.QParam.c_eval_of_comUnitary hd C U hU) pre post hA hE hpost hrun

/-- ★★★★★ **THE PHASE ARM, AS A COROLLARY OF THE STATE MAP.**  Kept under its own name because it
    is what a phase row wants to cite, and because the `.smul` shape is what makes the eigenvector
    reading obvious — but it no longer duplicates the proof. -/
theorem specTriple_of_phase_eigen_com
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (hd : 0 < dim)
    (C : BaseCom dim) (U : BaseUCom dim) (hU : FormalRV.QParam.comUnitary C = some U)
    (pre : Ket) (e : SExpr)
    (hA : b.assumes = some { ket := pre })
    (hE : b.ensures = some { ket := .smul e pre })
    (hrun : underBinders de fuel b.binders c (fun c' =>
        uc_eval U * Ket.toVec de fuel c' dim pre
          = (SExpr.evalF de fuel c' e) • Ket.toVec de fuel c' dim pre)) :
    specTriple b de fuel c dim C :=
  specTriple_of_state_map b de fuel c dim hd C U hU pre (.smul e pre) hA hE rfl
    (underBinders_mp1 de fuel b.binders c _ _
      (fun c' h => by rw [h, toVec_smul]) hrun)

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `hrun` is an EIGENVECTOR equation, and an unsatisfiable one
    would make the driver prove nothing while going green
    (`unsatisfiable-hypothesis-passes-every-gate`).  It is inhabited, and at a NON-TRIVIAL
    eigenvalue: `Z` on `|1⟩_q[0]` has eigenvalue `-1`.

    ★ Stated through the real `Ket.toVec` path — the writer is parsed-corpus shaped
    (`.ketConst true (.one .q (.lit 0))`), not a bare `f_to_vec` — so it witnesses the hypothesis
    the DRIVER asks for and not a weaker cousin of it.  ⚠ The eigenvalue is `-1`, not `1`: a
    witness at `λ = 1` would be satisfied by the identity and would not exercise the phase at
    all. -/
theorem specTriple_of_phase_eigen_is_satisfiable
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (hd : 0 < dim) :
    uc_eval (BaseUCom.Z 0 : BaseUCom dim)
        * Ket.toVec de fuel c dim (.w (.ketConst true (.one .q (.lit 0))))
      = (-1 : ℂ) • Ket.toVec de fuel c dim (.w (.ketConst true (.one .q (.lit 0)))) := by
  have hw : Band.wires de fuel c (Band.one Space.q (SExpr.lit 0)) = [0] := by
    simp [Band.wires, toN, toI, SExpr.evalF]
  have hb : basisOf de fuel c (Writer.ketConst true (Band.one Space.q (SExpr.lit 0)))
      (fun _ => false) = setAt (fun _ => false) 0 true := by
    simp [basisOf, hw]
  rw [toVec_of_isBasis _ _ _ _ _ rfl, hb, f_to_vec_Z_uc_eval dim 0 hd]
  simp [setAt]

/-! ### §14b ★★★★★★ THE `|−⟩` ARM OF `toVec` — the normalisation every phase row needs

⚠⚠ `FormalRV.Examples.DJ.Parsed.lean:619` recorded this as **OWED, NOT PROVED**: "`branchOver` over a one-wire band
emits exactly `minusAt`'s two branches and the coefficients agree (`1/√2 = √2/2`) … but the
`List.map`/`List.sum` normalisation and the `•`-scalar matching did not close under `simp`/`ring_nf`
in the time budgeted.  It is a COMPUTATION, not a mathematical gap."  Discharged here.

★ IN RAIL, NOT IN `DJParsed`, because `kickbackCX`, `djOracle`, `dj`, `mcz` and `groverOracle` all
need the SAME object.  Stated against DJ's `minusAt` rather than re-spelling its two branches, so
there is one `|−⟩` state in the tree and not two (`one-canonical-proof-path-no-second-rail`). -/

private theorem one_div_sqrt2_C :
    (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [div_eq_div_iff hne (two_ne_zero), one_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem neg_one_div_sqrt2_C :
    (-1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) = (-1 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2) := by
  rw [← one_div_sqrt2_C]; ring

/-- ⚠ `simp` normalises `1 / ↑√2` to `(↑√2)⁻¹`, and `minusAt` is written `↑√2 / 2`.  This is the
    form the normalisation actually lands in — the SHAPE mismatch that stalled the previous
    attempt at this bridge. -/
private theorem inv_sqrt2_C :
    (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  rw [← one_div_sqrt2_C, one_div]

-- ⚠ `setAt_eq_update'` WAS HERE, private, and is DELETED: §11c's public `setAt_eq_update` is the
--   same statement and sits ABOVE its only consumer.  Its own docstring asked for exactly this
--   ("should be re-pointed here"), so the private copy was retired rather than kept beside a
--   public twin.  ⚠ A THIRD copy still lives at `FormalRV.Examples.DJ.Parsed.lean:615` — out of this lane, but it is
--   now the ONLY remaining duplicate (`one-canonical-proof-path-no-second-rail`).

/-- ★★★★★★ **`|−⟩_q[e]` ON TOP OF A BASIS WRITER IS DJ's `minusAt`.**  The `⊗` runs the right
    writer on the single branch the left one produced, so the whole state is `minusAt` at the
    `|−⟩` wire over the basis assignment the left writer wrote. -/
theorem toVec_tensor_minus (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w : Writer) (hw : isBasisWriter w = true) (e : SExpr) :
    Ket.toVec de fuel c dim (.w (.tensor w (.ketMinus (.one .q e))))
      = FormalRV.Examples.DJ.Spec.minusAt dim (toN (SExpr.evalF de fuel c e))
          (basisOf de fuel c w (fun _ => false)) := by
  simp [Ket.toVec, Ket.denote, Writer.denote, denote_singleton_of_isBasis de fuel c w hw,
        Band.wires, branchOver, FormalRV.Examples.DJ.Spec.minusAt, neg_one_div_sqrt2_C,
        setAt_eq_update, inv_sqrt2_C]

/-- ★★★★★★ **THE KICKBACK, ON THE CORPUS RAIL — the phase rows' workhorse.**  A `CX` whose TARGET
    carries the `|−⟩` has the parsed `assumes` state as an EIGENVECTOR, with eigenvalue `±1` read
    off the CONTROL's bit.  §14's driver wants exactly this shape, so a kickback row is now this
    lemma plus a value-calculus step and nothing else.

    ★ This is `cnot_minusAt` (DJ.lean:1698) lifted from `minusAt` onto the PARSE, which is what
    `the-obligation-must-BE-the-parse` asks for. -/
theorem cx_minus_eigen (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w : Writer) (hw : isBasisWriter w = true) (e : SExpr) (b : Nat)
    (hb : b < dim) (ht : toN (SExpr.evalF de fuel c e) < dim)
    (hbt : b ≠ toN (SExpr.evalF de fuel c e)) :
    uc_eval (BaseUCom.CNOT b (toN (SExpr.evalF de fuel c e)) : BaseUCom dim)
        * Ket.toVec de fuel c dim (.w (.tensor w (.ketMinus (.one .q e))))
      = (if (basisOf de fuel c w (fun _ => false)) b then (-1 : ℂ) else 1)
          • Ket.toVec de fuel c dim (.w (.tensor w (.ketMinus (.one .q e)))) := by
  rw [toVec_tensor_minus de fuel c dim w hw e]
  exact FormalRV.Examples.DJ.Spec.cnot_minusAt dim b _ hb ht hbt _

/-! ### §14c ★★★★★★ THE CNOT **CASCADE** INTO A `|−⟩` WIRE IS A SINGLE SIGN

§14b handles ONE `CX`.  The corpus's phase rows are loops: `djOracle` is a `for` emitting one
`CX(k, n)` per set bit of the secret, and it lowers to a `foldl` of `useq` over `cskip`.  This
section collapses the whole cascade to one eigenvalue, which is what §14's `_com` arm consumes.

★ THE SIGN IS AN XOR-PARITY, and `maskParity` is written to mirror the corpus's own `djF`
recursion character for character:

    define djF(0, a, x)   = 0
    define djF(k+1, a, x) = (bit(a, k) * bit(x, k)) ⊕ djF(k, a, x)

so the row's value step is a match against the parse rather than a re-derivation. -/

/-- The XOR-parity of `a ∧ g` strictly below `m` — the corpus's `djF`, as a Lean function. -/
def maskParity (a : Nat) (g : Nat → Bool) : Nat → Bool
  | 0     => false
  | m + 1 => xor (a.testBit m && g m) (maskParity a g m)

/-- ★ `maskParity` reads its assignment only BELOW the bound, so a row may hand it the parsed band
    assignment (which is `false` off the band) and match it against `Nat.testBit` of the band's
    value.  Without this the two spellings would have to agree everywhere, which they do not. -/
theorem maskParity_congr (a : Nat) (g g' : Nat → Bool) :
    ∀ m, (∀ k, k < m → g k = g' k) → maskParity a g m = maskParity a g' m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ k ih =>
      intro h
      rw [maskParity, maskParity, ih (fun j hj => h j (by omega)), h k (by omega)]

/-- `(-1)^·` turns XOR into multiplication. -/
private theorem sign_xor (p q : Bool) :
    (if xor p q then (-1 : ℂ) else 1)
      = (if p then (-1 : ℂ) else 1) * (if q then (-1 : ℂ) else 1) := by
  cases p <;> cases q <;> norm_num

/-- ★★★★★★ **THE CASCADE'S EIGENVALUE.**  A chain of `CX(k, N)` — one per set bit of `a` — has
    `minusAt dim N g` as an eigenvector, with eigenvalue `(-1)^{parity of a ∧ g}`.

    ★ It returns the EXTRACTED unitary alongside the eigenvector equation, because §14's `_com`
    arm needs both and proving them separately would mean two inductions over the same fold.

    ⚠ The hypothesis is BOUNDED (`∀ k < m`), not `∀ k` — an unbounded cell hypothesis is
    unsatisfiable here exactly as `loop-rule-cell-hypothesis-must-be-bounded` records. -/
theorem cnotCascade_minusAt (dim N a : Nat) (hd : 0 < dim) (hN : N < dim) (g : Nat → Bool) :
    ∀ m, (∀ k, k < m → k < dim ∧ k ≠ N) →
      ∃ u : BaseUCom dim,
        FormalRV.QParam.comUnitary
            ((List.range m).foldl (fun acc k => Com.useq acc
                (if a.testBit k then Com.embedU (BaseUCom.CNOT k N) else Com.cskip))
              Com.cskip) = some u
        ∧ uc_eval u * FormalRV.Examples.DJ.Spec.minusAt dim N g
            = (if maskParity a g m then (-1 : ℂ) else 1)
              • FormalRV.Examples.DJ.Spec.minusAt dim N g := by
  intro m
  induction m with
  | zero =>
      intro _
      refine ⟨BaseUCom.SKIP, rfl, ?_⟩
      rw [uc_eval_SKIP_eq_one hd, Matrix.one_mul]
      simp [maskParity]
  | succ k ih =>
      intro hk
      obtain ⟨hkd, hkN⟩ := hk k (by omega)
      obtain ⟨u, hu, hact⟩ := ih (fun j hj => hk j (by omega))
      -- the cell at `k`, and its own action on the `|−⟩` state
      refine ⟨UCom.seq u (if a.testBit k then BaseUCom.CNOT k N else BaseUCom.SKIP), ?_, ?_⟩
      · rw [List.range_succ, List.foldl_append]
        refine FormalRV.QParam.comUnitary_useq hu ?_
        by_cases hb : a.testBit k
        · simp only [hb, if_pos]; rfl
        · simp only [hb, Bool.false_eq_true, if_neg, if_false]; rfl
      · rw [show uc_eval (UCom.seq u (if a.testBit k then (BaseUCom.CNOT k N : BaseUCom dim)
                else BaseUCom.SKIP))
              = uc_eval (if a.testBit k then (BaseUCom.CNOT k N : BaseUCom dim)
                  else BaseUCom.SKIP) * uc_eval u from rfl,
            Matrix.mul_assoc, hact, Matrix.mul_smul]
        have hcell : uc_eval (if a.testBit k then (BaseUCom.CNOT k N : BaseUCom dim)
              else BaseUCom.SKIP) * FormalRV.Examples.DJ.Spec.minusAt dim N g
            = (if a.testBit k && g k then (-1 : ℂ) else 1)
              • FormalRV.Examples.DJ.Spec.minusAt dim N g := by
          by_cases hb : a.testBit k
          · rw [if_pos hb, FormalRV.Examples.DJ.Spec.cnot_minusAt dim k N hkd hN hkN g, hb]
            simp
          · rw [if_neg hb, uc_eval_SKIP_eq_one hd, Matrix.one_mul]
            simp [hb]
        rw [hcell, smul_smul, maskParity, sign_xor, mul_comm]

/-! ### §14d ★★★★★★ THE **Σ** ARM — a uniform-superposition row

§14/§14b/§14c are the PHASE half of the phase/Σ/measurement layer.  This is the Σ half, and it has
the same shape: §11 built `toVec_sum` and, like `toVec_smul` before it, nothing consumed it.

★ THE OBSERVATION.  `ensures {{ Σ x < 2^n . (1/sqrt(2^n)) * |x⟩_q[base,base+n) }}` is a `Ket.sum`,
so `Assertion.asWriter` is `none` and the row lands in the state-EQUALITY arm — the same arm the
phase rows use, reached by a different §11 lemma.  And the state it names is ALREADY BUILT:
`FormalRV.QParam.Ex1.uniformBand`, whose `bandMat_on_zeros_norm` is `H^⊗n |0…0⟩` at abstract `dim`,
`base` and `n`.  So a Σ row is a TRANSPLANT, exactly as `djOracle` was — the work is joining the
parse to that object, not doing the linear algebra. -/

/-- ⚠ `toVec_sum`'s `(j : ℂ)` is elaborated as a coercion of the LIST, not of the element, so its
    right-hand side is a `List.flatMap (fun a => [↑a])` and not the `List.map` it reads as. This
    turns it back into a map over ℕ, which is the form a row's per-branch lemma matches. -/
theorem map_flatMap_singleton {α β γ : Type*} (g : β → γ) (h : α → β) (l : List α) :
    List.map g (l.flatMap (fun a => [h a])) = List.map (fun a => g (h a)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- `toVec_sum` produces a `List.range` sum; `uniformBand` is a `Finset.range` sum. -/
theorem finset_range_sum_eq_list {β : Type*} [AddCommMonoid β] (f : Nat → β) :
    ∀ n, ∑ x ∈ Finset.range n, f x = ((List.range n).map f).sum := by
  intro n
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append]; simp

/-- ★★★★★ **THE PARSED CONTIGUOUS BAND WRITE IS `Ex1.bandAssign`.**  `q[base, base+n)` is
    `strideWires base 1 n`, and writing `v` across it is exactly what `bandAssign` names. -/
theorem writeBits_range_base (base n v : Nat) :
    writeBits (strideWires base 1 n) v (fun _ => false)
      = FormalRV.QParam.Ex1.bandAssign base n v := by
  funext j
  by_cases h : base ≤ j ∧ j < base + n
  · obtain ⟨h1, h2⟩ := h
    have hj : j = base + 1 * (j - base) := by omega
    rw [hj, writeBits_stride_at base 1 v (by omega) n _ (j - base) (by omega)]
    simp only [FormalRV.QParam.Ex1.bandAssign]
    rw [if_pos (by omega)]
    congr 1
    omega
  · rw [writeBits_stride_off base 1 v n _ j (fun i hi => by omega)]
    simp only [FormalRV.QParam.Ex1.bandAssign]
    rw [if_neg h]

/-- ★★★★★★ **THE PARSED UNIFORM SUPERPOSITION *IS* `Ex1.uniformBand`.**  The Σ counterpart of
    §14b's `toVec_tensor_minus`: one lemma, and the row never writes a `2ⁿ`-term sum itself.

    ⚠ The hypotheses are stated under `c.withVar xv z` for an ARBITRARY `z`, because `toVec_sum`
    re-reads the band expressions once per branch — a hypothesis at the OUTER `c` would not reach
    them.  Same trap as §14c's `hn`/`ha`. -/
theorem toVec_uniform_band (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (xv : String) (NE BE HE SE : SExpr) (base n : Nat)
    (hN : toN (SExpr.evalF de F c NE) = 2 ^ n)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) BE = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) HE = ((base + n : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar xv (j : ℂ)) (SExpr.var xv)) = j)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) SE
            = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    Ket.toVec de F c dim
        (.sum xv NE (.smul SE (.w (.ketE (.var xv) (.range .q BE HE)))))
      = FormalRV.QParam.Ex1.uniformBand dim base n := by
  rw [toVec_sum, hN]
  have hbr : ∀ j : Nat,
      Ket.toVec de F (c.withVar xv (j : ℂ)) dim (.smul SE (.w (.ketE (.var xv) (.range .q BE HE))))
        = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))
          • f_to_vec dim (FormalRV.QParam.Ex1.bandAssign base n j) := by
    intro j
    rw [toVec_smul, hS, toVec_of_isBasis _ _ _ _ _ rfl]
    congr 2
    simp only [basisOf,
      wires_range_q de F _ BE HE base (base + n) (hB _) (hH _), Nat.add_sub_cancel_left, hX j]
    exact writeBits_range_base base n j
  -- ⚠ `simp`, not `rw`: the `do`-notation form is not SYNTACTICALLY a `flatMap`, so `rw` cannot
  -- match `map_flatMap_singleton` against it, though `simp` normalises it first.
  simp [hbr, List.smul_sum, FormalRV.QParam.Ex1.uniformBand, finset_range_sum_eq_list,
        map_flatMap_singleton, Function.comp_def]

/-- ★★★★★★ **THE H-BAND ROW, ONCE.**  `|0⟩_q[b,b+n)` ↦ `Σ x < 2ⁿ . (1/√2ⁿ)·|x⟩_q[b,b+n)` is
    declared by BOTH `primer.prog` and `Shor.prog`, with different binder names and different
    `DefEnv`s.  Proving it per file would be the `composed-columns-were-about-hand-built-circuits`
    mistake in miniature, so it is proved here over an arbitrary block and instantiated twice
    (`prove-parametrically-never-instantiate`).

    ⚠ NOTE WHAT IS **NOT** A HYPOTHESIS: the band expressions are never evaluated at the OUTER `c`.
    `|0⟩_band` writes `false` over an already-all-`false` assignment, so the `assumes` side does not
    care which wires the band names — only the `ensures` side does, and it reads them under the
    `Σ`'s own binder.  An earlier version carried two outer-`c` hypotheses that no step used. -/
theorem specTriple_of_hband
    (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (xv : String) (BE NE : SExpr) (base n : Nat)
    (hbind : b.binders = [])
    (hA : b.assumes = some { ket := .w (.ketConst false (.range .q BE (BE.add NE))) })
    (hE : b.ensures = some { ket := (Ket.sum xv ((SExpr.lit 2).pow NE)
            (.smul ((SExpr.lit 1).div ((SExpr.lit 2).pow NE).sqrt)
              (.w (.ketE (.var xv) (.range .q BE (BE.add NE)))))) })
    (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) BE = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) (BE.add NE) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow NE)) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow NE).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple b de F c dim (FormalRV.QParam.Ex1.hBandCom dim base n) := by
  refine specTriple_of_conjugation b de F c dim _
    (FormalRV.QParam.Ex1.bandMat dim base n)
    (FormalRV.QParam.Ex1.c_eval_hBandCom dim base n) _ _ hA hE rfl ?_
  rw [hbind]
  have hpre : Ket.toVec de F c dim
        (.w (.ketConst false (.range .q BE (BE.add NE))))
      = FormalRV.QParam.Ex1.zeroKet dim := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf]
    exact foldl_setAt_false_eq _ _ (fun _ => rfl)
  show FormalRV.QParam.Ex1.bandMat dim base n * Ket.toVec de F c dim _
      = Ket.toVec de F c dim _
  rw [hpre, toVec_uniform_band de F c dim xv _ _ _ _ base n hbnd hB hH
        (fun j => by
          refine valN_toN ?_
          refine valN_var _ _ _ _ _ ?_
          simp [Ctx.withVar, Ctx.lookupVar]) hS]
  exact FormalRV.QParam.Ex1.bandMat_on_zeros_norm dim base n hfit

/-! ### §14d′ THE H-BAND ROW AT A **STRIDED** BAND

⚠⚠ **`specTriple_of_hband` IS THE CONTIGUOUS CASE AND `Gidney2025.prog` HAS NONE OF THOSE.**
That lane lays every register out at stride three (`q[accBase+1, accBase + 3*maskBits + 1 : 3)`),
so its `scatterBand` is a band of Hadamards on `accBase + 3*b + 1` — a family the `base + i` rail
cannot name.  `QParam.Ex1_HBandWires` generalises the band's linear algebra to an arbitrary
DISTINCT-wire family, and `Ex1_ParallelH` §4a now derives the contiguous case FROM it, so there is
still one rail rather than two.  These three lemmas are the corpus-side half. -/

/-- ★ the strided twin of `writeBits_range_base`.  ⚠ `0 < st` is what makes the family injective —
at `st = 0` every cell is the same wire and the band collapses. -/
theorem writeBits_stride_base (a st n v : Nat) (hst : 0 < st) :
    writeBits (strideWires a st n) v (fun _ => false)
      = FormalRV.QParam.Ex1W.bandAssignW (fun i => a + st * i) n v := by
  have hinj : ∀ p q, p < n → q < n →
      (fun i => a + st * i) p = (fun i => a + st * i) q → p = q := by
    intro p q _ _ h
    exact Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel h)
  funext j
  by_cases h : ∃ i, i < n ∧ j = a + st * i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [writeBits_stride_at a st v hst n _ i hi,
      FormalRV.QParam.Ex1W.bandAssignW_at (fun i => a + st * i) v n i hi hinj]
  · push_neg at h
    rw [writeBits_stride_off a st v n _ j (fun i hi he => h i hi he),
      FormalRV.QParam.Ex1W.bandAssignW_off (fun i => a + st * i) v n j
        (fun i hi he => h i hi he)]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE PARSED UNIFORM SUPERPOSITION OVER A STRIDED BAND *IS* `Ex1W.uniformBandW`.** -/
theorem toVec_uniform_band_stride (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (xv : String) (NE LO HI ST SE : SExpr) (a st n : Nat) (hst : 0 < st)
    (hN : toN (SExpr.evalF de F c NE) = 2 ^ n)
    (hLo : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) LO = (a : ℂ))
    (hHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) HI = ((a + st * n : Nat) : ℂ))
    (hSt : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) ST = (st : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar xv (j : ℂ)) (SExpr.var xv)) = j)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) SE
            = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    Ket.toVec de F c dim
        (.sum xv NE (.smul SE (.w (.ketE (.var xv) (.strided .q LO HI ST)))))
      = FormalRV.QParam.Ex1W.uniformBandW dim (fun i => a + st * i) n := by
  rw [toVec_sum, hN]
  have hwires : ∀ z : ℂ, Band.wires de F (c.withVar xv z) (Band.strided Space.q LO HI ST)
      = strideWires a st n := by
    intro z
    rw [wires_strided_q de F _ LO HI ST a (a + st * n) st (hLo z) (hHi z) (hSt z) hst,
      show a + st * n - a + st - 1 = st * n + st - 1 from by omega, stride_cells n st hst]
  have hbr : ∀ j : Nat,
      Ket.toVec de F (c.withVar xv (j : ℂ)) dim
          (.smul SE (.w (.ketE (.var xv) (.strided .q LO HI ST))))
        = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))
          • f_to_vec dim (FormalRV.QParam.Ex1W.bandAssignW (fun i => a + st * i) n j) := by
    intro j
    rw [toVec_smul, hS, toVec_of_isBasis _ _ _ _ _ rfl]
    congr 2
    simp only [basisOf, hwires, hX j]
    exact writeBits_stride_base a st n j hst
  simp [hbr, List.smul_sum, FormalRV.QParam.Ex1W.uniformBandW, finset_range_sum_eq_list,
        map_flatMap_singleton, Function.comp_def]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE H-BAND ROW, AT A STRIDED BAND.**  `|0⟩_band` ↦ `Σ x < 2ⁿ . (1/√2ⁿ)·|x⟩_band`,
where the band names `a, a+st, …, a+st(n-1)`.

⚠ `hfit` IS PER-WIRE, not `a + st*n ≤ dim`.  A strided band's TOP is `a + st*(n-1)`, and the
block's own `requires` states it that way (`∀ k < maskBits . accBase + 3*k + 1 < dim`) — reading it
as an interval bound would be a stronger hypothesis than the artifact gives. -/
theorem specTriple_of_hband_stride
    (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (xv : String) (NE LO HI ST SE : SExpr) (a st n : Nat) (hst : 0 < st)
    (hbind : b.binders = [])
    (hA : b.assumes = some { ket := .w (.ketConst false (.strided .q LO HI ST)) })
    (hE : b.ensures = some { ket := (Ket.sum xv NE
            (.smul SE (.w (.ketE (.var xv) (.strided .q LO HI ST))))) })
    (hfit : ∀ i, i < n → a + st * i < dim)
    (hLo : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) LO = (a : ℂ))
    (hHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) HI = ((a + st * n : Nat) : ℂ))
    (hSt : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) ST = (st : ℂ))
    (hN : toN (SExpr.evalF de F c NE) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar xv z) SE
            = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple b de F c dim
      (FormalRV.QParam.Ex1W.hBandComW dim (fun i => a + st * i) n) := by
  have hinj : ∀ p q, p < n → q < n →
      (fun i => a + st * i) p = (fun i => a + st * i) q → p = q := by
    intro p q _ _ h
    exact Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel h)
  refine specTriple_of_conjugation b de F c dim _
    (FormalRV.QParam.Ex1W.bandMatW dim (fun i => a + st * i) n)
    (FormalRV.QParam.Ex1W.c_eval_hBandComW dim (fun i => a + st * i) n) _ _ hA hE rfl ?_
  rw [hbind]
  have hpre : Ket.toVec de F c dim (.w (.ketConst false (.strided .q LO HI ST)))
      = f_to_vec dim (fun _ => false) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf]
    exact foldl_setAt_false_eq _ _ (fun _ => rfl)
  show FormalRV.QParam.Ex1W.bandMatW dim (fun i => a + st * i) n * Ket.toVec de F c dim _
      = Ket.toVec de F c dim _
  rw [hpre, toVec_uniform_band_stride de F c dim xv NE LO HI ST SE a st n hst hN hLo hHi hSt
        (fun j => by
          refine valN_toN ?_
          refine valN_var _ _ _ _ _ ?_
          simp [Ctx.withVar, Ctx.lookupVar]) hS]
  exact FormalRV.QParam.Ex1W.bandMatW_on_zeros_norm dim (fun i => a + st * i) n hfit hinj

/-- ★ the `Com` fold `toBaseCom_unrollAsc` produces IS `hBandComW`. -/
theorem hBandComW_eq_foldl (dim : Nat) (wire : Nat → Nat) :
    ∀ n, FormalRV.QParam.Ex1W.hBandComW dim wire n
      = (List.range n).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.H (wire k)))) Com.cskip := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      rfl

/-- ★★★★★ **AN ASCENDING `Circ` LOOP OF `H`s LOWERS TO `hBandComW`**, at an ARBITRARY wire family
— the cell's own lowering is the only thing that names the family. -/
theorem toBaseCom_unrollAsc_HW {dim : Nat} (venv : List (String × Nat))
    (wire : Nat → Nat) (cell : Nat → Circ)
    (hcell : ∀ k, (cell k).toBaseCom [] dim venv 0 = some (Com.embedU (BaseUCom.H (wire k)))) :
    ∀ n, (FormalRV.QParam.unrollAsc cell n).toBaseCom [] dim venv 0
        = some (FormalRV.QParam.Ex1W.hBandComW dim wire n) := by
  intro n
  rw [toBaseCom_unrollAsc [] dim venv 0 cell _ hcell n, hBandComW_eq_foldl]

/-! ### §14e ★★★★★★ AN INVOLUTION REPEATED — `H^n` IS `I` OR `H`

`primer`'s `hLayerCollapsed` applies `H` to ONE wire `n` times, and its `ensures` is a Σ whose
coefficients (`hIter`) are exactly that parity case split. The content is `H² = I` and nothing
else, so it is stated over an arbitrary involution and the `H` instance is two lines. -/

/-- ★★★★★ **A CONSTANT PRODUCT OF AN INVOLUTION COLLAPSES BY PARITY.** -/
theorem prodAsc_const_involutive {dim : Nat} (M : Square dim) (hM : M * M = 1) :
    ∀ n, FormalRV.Examples.DJ.Spec.prodAsc (fun _ => M) n = if n % 2 = 0 then 1 else M := by
  intro n
  induction n with
  | zero => simp [FormalRV.Examples.DJ.Spec.prodAsc]
  | succ k ih =>
      rw [FormalRV.Examples.DJ.Spec.prodAsc_succ, ih]
      by_cases hk : k % 2 = 0
      · rw [if_pos hk, Matrix.mul_one, if_neg (by omega)]
      · rw [if_neg hk, hM, if_pos (by omega)]

/-- ★ `H` on a wire in range IS an involution. -/
theorem uc_eval_H_involutive (dim q : Nat) (hq : q < dim) :
    uc_eval (BaseUCom.H q : BaseUCom dim) * uc_eval (BaseUCom.H q : BaseUCom dim) = 1 := by
  rw [FormalRV.QParam.Ex1.uc_eval_H_eq_pad, pad_u_mul_pad_u, hMatrix_mul_hMatrix, pad_u_id hq]

/-- ★★★★★★ **`n` `H`s ON ONE WIRE, AS A CONJUGATION.**  The form `specTriple_of_conjugation`
    consumes: `I` at even `n`, `H` at odd `n`. -/
theorem c_eval_hRepeat (dim q : Nat) (hq : q < dim) (n : Nat) (ρ : DensityMat dim) :
    c_eval ((List.range n).foldl
        (fun acc _ => Com.useq acc (Com.embedU (BaseUCom.H q))) Com.cskip) ρ
      = (if n % 2 = 0 then 1 else uc_eval (BaseUCom.H q : BaseUCom dim)) * ρ
        * (if n % 2 = 0 then 1 else uc_eval (BaseUCom.H q : BaseUCom dim))ᴴ := by
  rw [FormalRV.Examples.DJ.Spec.c_eval_foldl_conj
        (fun _ => Com.embedU (BaseUCom.H q)) (fun _ => uc_eval (BaseUCom.H q))
        (fun _ _ => rfl) n ρ,
      prodAsc_const_involutive _ (uc_eval_H_involutive dim q hq) n]

/-- ⚠⚠ **ANTI-VACUITY.**  `cnotCascade_minusAt`'s bounded hypothesis is inhabited AND the sign is
    really `-1` somewhere — a witness at parity `false` would be met by the identity and would not
    exercise the cascade at all.  At `a = 1`, `g 0 = true`, one trip: parity is `true`. -/
theorem cnotCascade_minusAt_is_satisfiable :
    maskParity 1 (fun k => decide (k = 0)) 1 = true := by
  simp [maskParity]


/-! ## §15 ⚠⚠ THE BAND BORN READ-OFF LIVES IN `QParamMeaning`, NOT HERE — MY DUPLICATE, DELETED

I added a `bandOutcomeProb` here on 2026-08-23 after measuring that nothing checked a block's
`outcomes` line and that `CircBornRail.outcomeProb` was per-wire only.  **Both halves of that
measurement had gone stale before I wrote the code**: a concurrent session had already built the
whole column in `QParamMeaning` — `bandReadsProb`, `eventProb`, `outcomesHolds`, `specOutcomes` —
and `DJParsed`/`GroverParsed` already consume it.

★ USE `Meaning.bandReadsProb`, and note the spelling difference is not cosmetic:

    Meaning.bandReadsProb dim ws v ρ  =  trace (bandProj dim ws (testBit v) * ρ)      -- ONE-SIDED
    (mine)                            =  (trace (bandProj … * ρ * bandProjᴴ)).re      -- conjugated

They agree for a projector, but the one-sided form is the RIGHT one: a Born read needs
`P * ρ = ρ`, while an `ensures` needs the conjugation `P * ρ * Pᴴ = ρ`.  `bandReadsProb_of_support`
is stated against the first, and its docstring records that the tree previously had only the second
— which is why `outcomes` columns "looked harder than they are".

⚠ THE LESSON, PAID FOR: I had searched for this machinery EARLIER IN THE SESSION and correctly
found none.  A stale negative search is not a licence to build
(`search-for-the-parametric-calculus-before-hand-rolling`); on this tree, re-check HEAD immediately
before writing, not once per session. -/

end FormalRV.QParamSpec.BasisRail

-- reparse-2026-08-29
