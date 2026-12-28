import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Arithmetic.Correctness
-- for `decodeReg_eq_mod_of_testBit` / `decodeReg_succ_eq`, which `nat_mod_two_pow_succ_eq` below is
--   derived from rather than re-proved by hand against `Nat.testBit`.
import FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue
-- for `minusAt` / `cnot_minusAt`, the `|−⟩` state and its kickback, which §14b joins `toVec` to.
import FormalRV.QParamSpec.Basis.MinusKickback
-- for `conj_outer_product` / `smul_outer_product`, which §14's phase driver uses.
import FormalRV.Shor.MeasuredANDUncompute
-- for `unrollAsc` / `elab_forRange`, which §10 lowers.
import FormalRV.QParam.Elab
-- for `comUnitary` / `c_eval_of_comUnitary` — §14's cascade arm.  This module is the canonical
-- re-export location; `SignedBasis` owns the constant and there is no second one.
import FormalRV.QParam.Unitary
-- for `uniformBand` / `bandAssign` / `bandMat_on_zeros_norm` — §14d's Σ arm.  Its whole import
-- list (`QParam.Elab`, `GateLangLower`, `Core.DensitySem`) is already in this file's closure.
import FormalRV.QParam.Ex1_ParallelH
-- for `underBinders_mp1`, the only existing way to reason under a block's `∀` prefix.
import FormalRV.QParamSpec.QParam.QParamCompose
-- §8b′ only: `Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits`, which is Draper's `wn-eqn`
--   (`Σ_{i≥1} ⌊n/2ⁱ⌋ = n − w(n)`) at `p = 2`.  Checked before writing an induction: Mathlib has
--   the arithmetic, so §8b′ builds only the stationary-bound generalisation and the transport.
import Mathlib.Data.Nat.Digits.Lemmas

import FormalRV.QParamSpec.ExprLemmas

/-!
# The basis-action rule, the driver and the loop rule

The rule every basis-writer row needs from the density semantics (`c_eval_pure_of_basis_action`)
and its gate instances (`c_eval_x_pure`, `c_eval_cx_pure`, `c_eval_ccx_pure`); reading a `define`
(`NAME_unfold`); the driver `specTriple_of_basis_relabel`; the loop rule `c_eval_loop_basis`, by
which a `for` loop is a fold; reading a value out of a band write (`foldl_setAt_eq`); and `flip` as
XOR (`flip_eq_xor`, `testBit_flip`).
-/

namespace FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

/-! ## §1 The rule

Everything a basis-writer row needs from the density semantics. -/

/-- **A unitary with a known basis action relabels a pure basis outer product.**

This is the whole of step 4 for a basis row.  `c_eval` of an `embedU` is `U ρ Uᴴ`; when `ρ` is
`|f⟩⟨f|` and `U|f⟩ = |f'⟩`, the result is `|f'⟩⟨f'|` — no superposition is ever created, so no
amplitude bookkeeping is needed anywhere downstream.

Every gate below is a corollary.  Adding a new gate to the rail means supplying its
`gate_*_acts_on_basis` and nothing else. -/
theorem c_eval_pure_of_basis_action {dim : Nat} (U : BaseUCom dim) (f f' : BasisFn)
    (h : uc_eval U * f_to_vec dim f = f_to_vec dim f') :
    c_eval (Com.embedU U) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim f' * (f_to_vec dim f')ᴴ := by
  rw [c_eval_embedU_pure, h]

/-! ## §2 The gates — each a two-line instance of §1

These are the only place `Gate.toUCom_*` is unfolded on the corpus rail.  A row that reaches for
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

/-! ## §3 Reading a `define` — the one way

A `define` that does not resolve evaluates to `0`, silently.  `SExpr.evalF`'s `.app` arm returns
`0` both when the name is missing from the `DefEnv` and when the fuel runs out
(`QParamExpr.lean`), so a row proved against `de = []` would be a claim about the constant `0`.

The rule: a row that mentions a `define` is stated with the parsed `DefEnv` — the
`qparmspec_defs` constant for its own file — and unfolds it through a `rfl` lookup pin.

The recipe, the same for every `define` in the corpus (`bit`, `delta`, `popCountBelow`, `maj3`,
`hIter`, `djF`):

```
theorem NAME_lookup : DEFS.find? (fun p => p.1 == "NAME")
    = some ("NAME", { params := [...], body := ... }) := rfl     -- the kernel reduces this

theorem NAME_unfold (fuel : Nat) (c : Ctx) (args...) :
    SExpr.evalF DEFS (fuel+1) c (SExpr.app "NAME" [args...])
      = SExpr.evalF DEFS fuel { c with vars := (params.zip vals) ++ c.vars } BODY := by
  conv_lhs => rw [SExpr.evalF]      -- `conv_lhs`: a bare `rw` matches the RHS first
  rw [NAME_lookup]
  rfl
```

Three traps:
* `SExpr.evalF` is well-founded, so the unfold is not `rfl` — it needs the equation lemma.
* the `find?` is `rfl`, but `simp` does not do it: `"bit" == "maj3"` is `Bool`-valued, not a
  `Decidable` proposition, so neither `decide` nor `simp +decide` reduces it.  The kernel does.
* `rw [SExpr.evalF]` rewrites the first match, which is on the right-hand side.  Use `conv_lhs`.

`.app` is the only fuel-consuming arm, so a row with a `define` carries its fuel as `fuel + k`
for `k` at least the call depth. -/

/-! ## §4 The driver — a basis row is a basis-function claim, nothing more

`specTriple_of_basis_relabel` absorbs the prologue every basis row would otherwise open-code
(`unfold specTriple` / `rw [X_binders]` / `intro` / `show (match …)` / `rw [X_assumes, X_ensures]` /
`simp only [...]` / `rw [toVec_of_isBasis …]`) and the epilogue (`writer_*_is_padBand` rewrites,
`simp only [padBand, …]`, one `f_to_vec_proj_eq` per wire, a `calc` re-associating the projectors).
What a row must supply is one fact —
**the channel relabels the `assumes` assignment to some `act`, and `act` agrees with the `ensures`
cells** — and both halves are statements about `BasisFn`, i.e. pure computation.  No matrix algebra
reaches the row at all.

Scope: this covers rows whose `assumes` and `ensures` are basis writers
(`ketE`/`ketConst`/`tensor`).  It does not cover `|±⟩` (`isBasisWriter` is false), phase
(`.smul`), or Σ (`.sum`) rows — those land in `specTriple`'s state-equality arm and go through
`toVec_smul` / `toVec_sum` (§11). -/

/-- the pure state an assignment names. -/
noncomputable def pureOf (dim : Nat) (f : BasisFn) : DensityMat dim :=
  f_to_vec dim f * (f_to_vec dim f)ᴴ

/-! ### The three gate corollaries at the `pureOf` spelling

§1/§2 state `c_eval_x_basis` / `_cx_` / `_ccx_` at the unfolded `f_to_vec dim f * (…)ᴴ`,
because `pureOf` is defined here and they come earlier in the file.  The two are defeq but `rw`
matches syntactically, so every row that works at `pureOf` — which is every row, since §4's driver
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

/-- the (wire, bit) cells a basis writer names. -/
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

/-- a basis writer's projector supports any assignment agreeing with its cells. -/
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
      rw [ihr hb.2 f (fun p hp => h p
        (by simp only [writerCells, List.mem_append]; exact Or.inr hp))]
      exact ihl hb.1 f (fun p hp => h p
        (by simp only [writerCells, List.mem_append]; exact Or.inl hp))
  | ketPlus b => intro hb _ _; simp [isBasisWriter] at hb
  | ketMinus b => intro hb _ _; simp [isBasisWriter] at hb

/-- **The driver.**  A row whose `assumes` and `ensures` are basis writers reduces to one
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

/-- **The anti-vacuity witness.**  `hrun`'s first conjunct is an agreement condition, and an
    `ensures` whose bands overlap with contradictory bits would make it unsatisfiable — at which
    point the driver proves nothing and still goes green
    (`unsatisfiable-hypothesis-passes-every-gate`). This witness shows the condition is
    inhabited. -/
theorem writerCells_agreement_is_satisfiable :
    ∀ p ∈ writerCells [] 0 default (Writer.ketConst false (Band.one Space.q (SExpr.lit 0))),
      p.1 < 1 ∧ (fun _ => false : BasisFn) p.1 = p.2 := by
  have hw : Band.wires [] 0 (default : Ctx) (Band.one Space.q (SExpr.lit 0)) = [0] := by
    simp [Band.wires, toN, toI, SExpr.evalF]
  intro p hp
  simp [writerCells, hw, List.zipIdx] at hp
  subst hp
  exact ⟨by omega, rfl⟩

/-- **Two bands that demand opposite bits at the same wire make the projector zero.**

`Writer.proj` of a `.tensor` is the product of the two projectors, and each band's is a product of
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

/-- **An overlapping `ensures` is unsatisfiable, not merely unprovable.**  With a zero
projector `satisfiesWriter` reads `0 = ρ`, so the only state meeting such an `ensures` is the zero
matrix — which `c_eval` of a channel on a pure state never returns.

**This is why a `requires` column must separate every pair of wires its writers name**, and not
merely the pairs whose values happen to differ in the instance the author had in mind.  A band
separation stated one wire short does not weaken the row — it makes the row false on the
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

/-! ## §5 The loop rule — a `for` is a fold, and it relabels

Every remaining chain row in the corpus (`majChain`, `umaChainRev`, `majChainInv`, `revRegSwap`,
`prepConst`, `finalCxCascade`, the Gidney cascades) is a `for` over a cell.  Without this they
would each carry their own induction; with it they carry an arithmetic fold and nothing else.

The invariant travels with the accumulator — at each step the circuit built so far carries the
initial assignment `f0` to the current `f`.  That is what makes the induction go through; the
naive form (invariant on the cell alone) does not, because the accumulator is not the identity
after the first trip.

`elab_forRange_peel` (`FormalRV/QParam/Elab.lean`) is the elaboration-side counterpart —
one more trip appends one more cell.  The two together are what a "for all widths" row needs.

**The cell hypothesis is bounded, and that is not a convenience.**  A parametric cell's wires
grow with the trip index — `finalCxCascade`'s trip `k` drives `CX(3*k, 3*k+1)` — so
`c_eval_cx_basis`'s `t < dim` is available only for the trips the loop actually makes.  Stated at
`∀ k` this rule would be unusable by every row it was written for: no `dim` bounds a cell at an
arbitrary `k`, and `c_eval` of an out-of-range `embedU` is not a relabelling.  The membership form
costs one `List.mem_range.mp` at the use site and nothing else. -/

/-- **The loop rule.**  If every cell the loop runs relabels a basis assignment, the whole
    loop relabels by the corresponding fold.  The invariant travels with the accumulator, which is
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

/-- the identity accumulator every loop starts from — `cskip` is `fun ρ => ρ`. -/
theorem c_eval_cskip_pure {dim : Nat} (f : BasisFn) :
    c_eval (Com.cskip : BaseCom dim) (pureOf dim f) = pureOf dim f := rfl

/-- the loop rule, specialised to the shape a lowered `for` actually has: a fold from `cskip`. -/
theorem c_eval_loop_basis {dim : Nat} (cell : Nat → BaseCom dim) (act : Nat → BasisFn → BasisFn)
    (L : List Nat)
    (hcell : ∀ k ∈ L, ∀ f, c_eval (cell k) (pureOf dim f) = pureOf dim (act k f))
    (f : BasisFn) :
    c_eval (L.foldl (fun acc k => Com.useq acc (cell k)) Com.cskip) (pureOf dim f)
      = pureOf dim (L.foldl (fun g k => act k g) f) :=
  c_eval_foldl_basis cell act L hcell Com.cskip f f rfl

/-- **Anti-vacuity for the bound.**  The bounded hypothesis would be pointless if it were only
    ever met at `∀ k` anyway.  This witness has a cell whose wire is the trip index, so `k < dim`
    is exactly what membership supplies and the `∀ k` form could not have been used. -/
theorem c_eval_loop_basis_bound_is_satisfiable (dim : Nat) (h2 : 2 ≤ dim) (f : BasisFn) :
    c_eval ((List.range 2).foldl
              (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X k))) (Com.cskip : BaseCom dim))
            (pureOf dim f)
      = pureOf dim ((List.range 2).foldl (fun g k => update g k (!g k)) f) :=
  c_eval_loop_basis _ _ (List.range 2)
    (fun k hk g => c_eval_x_basis dim k (by have := List.mem_range.mp hk; omega) g) f

/-! ## §6 Reading a value out of a band write

Every row so far used single-wire bands (`.one`).  Every remaining row uses ranges — `q[0, 3*n)`,
`q[base+2, base+2*bits+1 : 2)` — so `basisOf` becomes a `writeBits` over a list and a proof must be
able to read a wire out of it.  Nothing in the tree could.

The agreement formulation avoids `Nodup` entirely: if every write to `w` agrees on `b`, the result
at `w` is `b`, whatever the order.  That is strictly weaker than requiring distinct wires and it is
what the corpus's strided bands actually satisfy. -/

/-- a wire no write in the list touches keeps its old value. -/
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

/-- the same two facts for the fixed-bit fold over a bare wire list — the shape `basisOf`'s
`ketConst` arm actually produces (`(b.wires …).foldl (fun g w => setAt g w bit) f`), as opposed to
the `List (Nat × Bool)` fold `writeBits` produces.

`Corpus/MeasAdder/Proof.lean:5300` carries a local copy of the `notMem` half.  It predates this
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

/-- **Reading a value out of a band write.**  If every write to `w` agrees on `b`, the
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
        push Not at hlater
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

/-! ## §7 The integer model is the bit model — `flip` is xor

`MeasAdder.prog` specifies its gadgets by an integer-level model of what the gates do:

```
define flip(x, k)       = if bit(x, k) = 1 then x - 2^k else x + 2^k
define xorInto(x, k, v) = if v = 1 then flip(x, k) else x
define cxV(u, w, x)     = xorInto(x, w, bit(x, u))          -- CX u → w, on the integer x
define vFirst(x)        = cxV(2, 4, cxV(2, 3, ccxV(0, 1, 2, x)))
```

`vFirst` is the body of `gidneyFirst` (`CCX(0,1,2); CX(2,3); CX(2,4)`), written arithmetically.  So
every MeasAdder row reduces to one bridge: the corpus's arithmetic flip is the semantics' bitwise
flip.  Without it a `basisOf` computation and a `define` value cannot be compared at all.

The `false` branch is the real content — adding `2^k` when bit `k` is clear cannot carry past it,
which needs the low `k+1` bits to be below `2^k` (`lowpart_lt`).  `Nat.testBit_two_pow_add_eq` and
`_gt` cover `j = k` and `j < k`; `j > k` is the case Mathlib does not have and is proved here by
splitting `x` at `2^(k+1)`.
The `true` branch then costs nothing: set `y := x ^^^ 2^k`, whose bit `k` is clear, and the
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

/-- bit `k` clear ⟹ adding `2^k` is XOR: no carry can escape bit `k`. -/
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
      rw [e2, Nat.testBit_two_pow_mul_add _ hb2, ite_eq_right (by omega)]
      conv_rhs => rw [← e1]
      rw [Nat.testBit_two_pow_mul_add _ hb1, ite_eq_right (by omega)]
    rw [key]
    have : ¬ (k = j) := by omega
    simp [this]

/-- **`flip` is XOR — both branches.**  The corpus writes a bit-flip as arithmetic
    (`if bit(x,k)=1 then x - 2^k else x + 2^k`); every MeasAdder row needs it as `x ^^^ 2^k`.
    The `true` branch needs no separate `2^k ≤ x` argument: set `y := x ^^^ 2^k`, note its bit `k`
    is clear, and the `false` branch gives `y + 2^k = x` — from which `x - 2^k = y` is
    arithmetic. -/
theorem flip_eq_xor (x k : Nat) :
    (if Nat.testBit x k then x - 2^k else x + 2^k) = x ^^^ 2^k := by
  cases h : Nat.testBit x k
  · simp only [Bool.false_eq_true, ite_false]
    exact add_two_pow_eq_xor x k h
  · simp only [ite_true]
    have hyk : Nat.testBit (x ^^^ 2^k) k = false := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow, h]; simp
    have hx : (x ^^^ 2^k) + 2^k = x := by
      rw [add_two_pow_eq_xor _ k hyk, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    omega

/-- …and therefore a flip changes exactly the one bit. -/
theorem testBit_flip (x k j : Nat) :
    Nat.testBit (x ^^^ 2^k) j = (Nat.testBit x j ^^ decide (k = j)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

/-- the corpus spells a bit as `(e >> k) % 2`; the semantics spells it `Nat.testBit`.  Every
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

/-- a set bit bounds the number below — this is what discharges `valN_sub`'s `y ≤ x` on the
    `true` branch of `flip`, where the corpus writes `x - 2^k`. -/
theorem two_pow_le_of_testBit (x k : Nat) (h : Nat.testBit x k = true) : 2 ^ k ≤ x := by
  by_contra hc
  rw [Nat.testBit_lt_two_pow (by omega : x < 2 ^ k)] at h
  exact Bool.noConfusion h

end FormalRV.QParamSpec.BasisRail
