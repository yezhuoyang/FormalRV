import FormalRV.Shor.ProgramAdapters.SignedLoop
import FormalRV.Shor.ProgramAdapters.SignedGadgetContract
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies

/-!
# ★★★★★★ THE LOOP RULE, GENERALISED — cells that are `useq` CHAINS, not single `embedU`s

`SignedLoop.lowersToUnitary_forRange` (`SignedLoop.lean:191-203`) is the rail's loop rule, and it
has one hypothesis that is much stronger than it looks:

    hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
              = some (Com.embedU (cellU k))

*exactly one* `Com.embedU`.  A cascade of `CX`s satisfies it (`cxCascadeShape_lowers_signed`); the
ideal read's cell does NOT, and that is proved here rather than asserted —
`phaseLadderCell_is_never_one_embedU` shows the hypothesis is unsatisfiable at every `u`, every
environment and every offset.  (This header used to add "and by nothing else in GE2021's ideal-QFT
arm"; nothing below surveys the other 32 gadgets, so that clause is gone.)  The shipped ideal
exponent read (`GE2021IdealQFT.lean:145-153`, gadget `gIdealIQFTRead`) has the cell

    (forRange "t" … (cphase …)) ⨾ Circ.H …

whose lowering is `Com.useq (a fold of embedUs) (Com.embedU (H …))` — a `useq`, so the rule does not
apply at all and the ideal read's unitary could not be named.  (That lowering is not prose either:
it is the rewrite `phaseLadderCell_is_never_one_embedU` performs, `toBaseCom_seq` over
`toBaseCom_forRange_foldl` with each cell `rfl`-equal to a single `Com.embedU (cphaseU …)`.)  This
module removes that restriction.

## What is here

* §1 `lowersToUnitary_seq` — `Circ.seq` composes, built from `CircBaseComBridge.toBaseCom_seq` and
  `comUnitary`'s `.useq` arm (`SignedCircBridge.lean:49-52`, the arm `comUnitary_useq_chain`
  witnesses).  ⚠ NOT NEW MATHEMATICS: this proof already existed INSIDE
  `SignedGadgetContract.signedGadget_seq` (`:79-91`), welded to the `SignedGadget` record.  What did
  not exist is the standalone `LowersToUnitary` lemma the loop rules need, and a consumer that only
  wants the lowering had to carry an `SMap` to get it.  ⚠ ORDER: `Circ.seq a b ↦ UCom.seq ua ub`
  with `a` FIRST, and
  `uc_eval (UCom.seq c₁ c₂) = uc_eval c₂ * uc_eval c₁`, so the CHANNEL is `ub ∘ ua`.
  `lowersToUnitary_seq_channel` states that with the matrices written out, so the convention is
  pinned by a theorem rather than by this comment.
* §2 the three loop forms with an ARBITRARY per-cell `BaseUCom`.  `toBaseCom`'s three arms fold
  differently (`GateLangLower.lean:126-147`) and the rules follow them: `forRange` is a `foldl` over
  `List.range (hi−lo)`, `forRangeH` a `foldr` over the same list, `forRangeDown` a `foldl` over the
  REVERSED `List.range hi` with the loop variable bound DIRECTLY (no `lo` offset).
* §3 the two non-triviality measures a consumer needs: `UHas` (a NAMED gate occurs as a leaf) and
  `app1CountAt` (a COUNT of single-qubit leaves at a wire).  Per the retired shape tests, neither
  `≠ cskip` nor "has a `useq` head" is used anywhere below.
* §4 the rules INSTANTIATED at the real GE2021 ideal read cell, anchored to the shipped gadget
  library through `Bodies.idealReadBody_is_library`.
* §5 the attributable controls, and §5b/§5c the SHIPPED semi-classical sibling — the converse
  rules (`lowersToUnitary_seq_inv`, `lowersToUnitary_forRange_refuses_of_cell`) and the theorem
  that separates the two reads at one schedule (`ideal_lowers_but_shipped_does_not`).

## ⚠ Scope, unchanged from the parent

Unitary only.  `comUnitary` is `none` at `Com.meas` by design (`SignedCircBridge.lean:53`), so a loop
containing a measured release is out of range.  §5's `seq_rule_cannot_swallow_meas` is the direct
reduction to `comUnitary_refuses_measurement` (`SignedCircBridge.lean:170`), and
`lowersToUnitary_seq_refuses_measured_tail` lifts the refusal to program text for a bare
`Circ.measure` in TAIL position.  §5b then proves the shapes the SHIPPED program actually contains —
a measured HEAD (`Circ.mzRecord`) and a `Circ.cphaseC` — and carries the refusal out through two
`seq`s and the enclosing `forRange`.

⚠ This module IS in the build graph — `FormalRV/Shor/ProgramAdapters.lean:375` imports it.  Any note
claiming it is untracked or outside the build is stale.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open Matrix

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE SEQ RULE -/

/-- **★★★★★★ `Circ.seq` LOWERS TO `UCom.seq`, IN THAT ORDER.**

`toBaseCom (seq a b) = useq (a's lowering) (b's lowering)` (`GateLangLower.lean:122-125`) and
`comUnitary (useq x y) = UCom.seq ux uy`, so the syntactic order is preserved: `a` first. -/
theorem lowersToUnitary_seq {dim : Nat} {aenv : ArrEnv} {env : VarEnv} {off : Nat}
    {a b : Circ} {ua ub : BaseUCom dim}
    (ha : LowersToUnitary aenv dim a env off ua)
    (hb : LowersToUnitary aenv dim b env off ub) :
    LowersToUnitary aenv dim (Circ.seq a b) env off (UCom.seq ua ub) := by
  obtain ⟨Ca, hCa, hua⟩ := lowersToUnitary_split ha
  obtain ⟨Cb, hCb, hub⟩ := lowersToUnitary_split hb
  unfold LowersToUnitary
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim aenv env off a b
        Ca Cb hCa hCb]
  simp only [Option.bind_some, comUnitary, hua, hub]

/-- **★★★★★ …AND THE MATRIX ORDER IS THE OPPOSITE ONE.**

`uc_eval (UCom.seq c₁ c₂) = uc_eval c₂ * uc_eval c₁`, so the channel of `Circ.seq a b` conjugates by
`uc_eval ub * uc_eval ua`.  Stated as a theorem because getting this backwards is invisible in the
syntax and fatal in the semantics. -/
theorem lowersToUnitary_seq_channel {dim : Nat} (hd : 0 < dim) {aenv : ArrEnv} {env : VarEnv}
    {off : Nat} {a b : Circ} {ua ub : BaseUCom dim}
    (ha : LowersToUnitary aenv dim a env off ua)
    (hb : LowersToUnitary aenv dim b env off ub) :
    ∃ C : BaseCom dim, (Circ.seq a b).toBaseCom aenv dim env off = some C
      ∧ ∀ ρ : DensityMat dim,
          c_eval C ρ = (uc_eval ub * uc_eval ua) * ρ * (uc_eval ub * uc_eval ua)ᴴ := by
  obtain ⟨C, hC, hu⟩ := lowersToUnitary_split (lowersToUnitary_seq ha hb)
  refine ⟨C, hC, fun ρ => ?_⟩
  rw [c_eval_of_comUnitary hd C _ hu, uc_eval_seq]

/-! ## §2. ★★★★★★ THE THREE LOOP FORMS, WITH ARBITRARY CELLS

`comUnitary_foldl_useq_embedU` (`SignedLoop.lean:175`) carries the fold through the extractor when
each cell is literally `Com.embedU (cellU k)`.  The two lemmas below are the same induction with
that requirement replaced by `comUnitary (cell k) = some (cellU k)` — which a `useq` chain
satisfies. -/

/-- The extractor commutes with a `foldl` of `useq` over ARBITRARY measurement-free cells. -/
theorem comUnitary_foldl_useq_of_cells {dim : Nat} (cell : Nat → BaseCom dim)
    (cellU : Nat → BaseUCom dim) (hcell : ∀ k, comUnitary (cell k) = some (cellU k)) :
    ∀ (l : List Nat) (c₀ : BaseCom dim) (u₀ : BaseUCom dim), comUnitary c₀ = some u₀ →
      comUnitary (l.foldl (fun a k => Com.useq a (cell k)) c₀)
        = some (l.foldl (fun a k => UCom.seq a (cellU k)) u₀) := by
  intro l
  induction l with
  | nil => intro c₀ u₀ h; exact h
  | cons k ks ih =>
      intro c₀ u₀ h
      refine ih (Com.useq c₀ (cell k)) (UCom.seq u₀ (cellU k)) ?_
      simp only [comUnitary, h, hcell k]

/-- The `foldr` twin — the shape `forRangeH` lowers to (head-first association). -/
theorem comUnitary_foldr_useq_of_cells {dim : Nat} (cell : Nat → BaseCom dim)
    (cellU : Nat → BaseUCom dim) (hcell : ∀ k, comUnitary (cell k) = some (cellU k))
    (c₀ : BaseCom dim) (u₀ : BaseUCom dim) (h₀ : comUnitary c₀ = some u₀) :
    ∀ (l : List Nat),
      comUnitary (l.foldr (fun k a => Com.useq (cell k) a) c₀)
        = some (l.foldr (fun k a => UCom.seq (cellU k) a) u₀) := by
  intro l
  induction l with
  | nil => exact h₀
  | cons k ks ih => simp only [List.foldr_cons, comUnitary, ih, hcell k]

/-- **★★★★★★ `forRange`, WITH A CELL THAT NEED NOT BE A SINGLE GATE.**

This is `lowersToUnitary_forRange` with `Com.embedU (cellU k)` weakened to "lowers to `cellU k`". -/
theorem lowersToUnitary_forRange_of_body {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ)
    (cell : Nat → BaseCom dim) (cellU : Nat → BaseUCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k))
    (hcell : ∀ k, comUnitary (cell k) = some (cellU k)) :
    LowersToUnitary aenv dim (Circ.forRange v lo hi b) env off
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun a k => UCom.seq a (cellU k)) BaseUCom.SKIP) := by
  unfold LowersToUnitary
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
        dim aenv env off v lo hi b cell hbody]
  exact comUnitary_foldl_useq_of_cells cell cellU hcell _ Com.cskip BaseUCom.SKIP rfl

/-- **★★★★★★ THE FORM A CONSUMER ACTUALLY HAS** — the per-cell hypothesis is itself a
`LowersToUnitary`, so loop rules and the seq rule chain without the caller ever naming a `BaseCom`.

The `BaseCom` witness is recovered with `Option.get`, not `Classical.choice`. -/
theorem lowersToUnitary_forRange_of_cells {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cellU : Nat → BaseUCom dim)
    (hcell : ∀ k, LowersToUnitary aenv dim b ((v, lo.eval env aenv + k) :: env) off (cellU k)) :
    LowersToUnitary aenv dim (Circ.forRange v lo hi b) env off
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun a k => UCom.seq a (cellU k)) BaseUCom.SKIP) := by
  have hs : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome = true := by
    intro k
    have h := hcell k
    unfold LowersToUnitary at h
    cases hb : b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
    | none => rw [hb] at h; simp at h
    | some C => rfl
  refine lowersToUnitary_forRange_of_body aenv env off v lo hi b
    (fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hs k)) cellU
    (fun k => (Option.some_get (hs k)).symm) (fun k => ?_)
  have h := hcell k
  unfold LowersToUnitary at h
  rw [← Option.some_get (hs k), Option.bind_some] at h
  exact h

/-- **★★★★★ `forRangeH`** — same generalisation, `foldr` seed (`GateLangLower.lean:134-140`). -/
theorem lowersToUnitary_forRangeH_of_body {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ)
    (cell : Nat → BaseCom dim) (cellU : Nat → BaseUCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k))
    (hcell : ∀ k, comUnitary (cell k) = some (cellU k)) :
    LowersToUnitary aenv dim (Circ.forRangeH v lo hi b) env off
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k a => UCom.seq (cellU k) a) BaseUCom.SKIP) := by
  unfold LowersToUnitary
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeH_foldr
        dim aenv env off v lo hi b cell hbody]
  exact comUnitary_foldr_useq_of_cells cell cellU hcell Com.cskip BaseUCom.SKIP rfl _

/-- **★★★★★ `forRangeDown`** — `foldl` over the REVERSED range, and the loop variable is bound
DIRECTLY (`(v, k) :: env`, no `lo` offset: `GateLangLower.lean:141-147`).  Getting either of those
two differences wrong is silent, which is why they are separate rules rather than one. -/
theorem lowersToUnitary_forRangeDown_of_body {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (hi : GExpr) (b : Circ)
    (cell : Nat → BaseCom dim) (cellU : Nat → BaseUCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, k) :: env) off = some (cell k))
    (hcell : ∀ k, comUnitary (cell k) = some (cellU k)) :
    LowersToUnitary aenv dim (Circ.forRangeDown v hi b) env off
      (((List.range (hi.eval env aenv)).reverse).foldl
        (fun a k => UCom.seq a (cellU k)) BaseUCom.SKIP) := by
  unfold LowersToUnitary
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeDown_foldl
        dim aenv env off v hi b cell hbody]
  exact comUnitary_foldl_useq_of_cells cell cellU hcell _ Com.cskip BaseUCom.SKIP rfl

/-! ## §3. NON-TRIVIALITY MEASURES — a NAMED GATE and a COUNT

⚠ Neither `≠ BaseUCom.SKIP` nor "has a `UCom.seq` head" appears anywhere below.  Both are known
worthless: the fold SEED supplies a head, and `SKIP` is `UCom.app1 U_I 0`, an honest gate.  The
`BaseCom`-level analogue of `app1CountAt` is `SignedLoweringCert.comOps`, which counts
`embedU`/`meas` leaves for the same reason. -/

/-- `UHas g u` — the gate term `g` occurs as a SUBTERM of `u`.

⚠ CORRECTED 2026-08-03: this said "used only at `g = BaseUCom.H w`", which was false — §4b also
instantiates it at `g = BaseUCom.CNOT 400 402` (`idealReadToy_contains_CNOT`), and that instance is
the one that distinguishes a ladder that RAN from a ladder that did not.  Both instances are NAMED
gates at named wires, which is the property that matters (V7). -/
def UHas {dim : Nat} (g : BaseUCom dim) : BaseUCom dim → Prop
  | UCom.seq a b      => g = UCom.seq a b ∨ UHas g a ∨ UHas g b
  | UCom.app1 u q     => g = UCom.app1 u q
  | UCom.app2 u m n   => g = UCom.app2 u m n
  | UCom.app3 u m n p => g = UCom.app3 u m n p

@[simp] theorem uHas_seq {dim : Nat} (g a b : BaseUCom dim) :
    UHas g (UCom.seq a b) ↔ (g = UCom.seq a b ∨ UHas g a ∨ UHas g b) := Iff.rfl

theorem uHas_self {dim : Nat} (g : BaseUCom dim) (u : BaseUnitary 1) (q : Nat)
    (h : g = UCom.app1 u q) : UHas g (UCom.app1 u q) := h

/-- Single-qubit-gate LEAVES sitting on wire `w`.  A count, not a shape. -/
def app1CountAt {dim : Nat} (w : Nat) : BaseUCom dim → Nat
  | UCom.seq a b      => app1CountAt w a + app1CountAt w b
  | UCom.app1 _ q     => if q = w then 1 else 0
  | UCom.app2 _ _ _   => 0
  | UCom.app3 _ _ _ _ => 0

@[simp] theorem app1CountAt_seq {dim : Nat} (w : Nat) (a b : BaseUCom dim) :
    app1CountAt w (UCom.seq a b) = app1CountAt w a + app1CountAt w b := rfl

theorem app1CountAt_H_self {dim : Nat} (w : Nat) :
    app1CountAt w (BaseUCom.H w : BaseUCom dim) = 1 := by
  show (if w = w then 1 else 0) = 1
  rw [if_pos rfl]

/-- `BaseUCom.SKIP` is `UCom.app1 U_I 0`, so it carries a leaf — but on wire `0`, and on no other. -/
theorem app1CountAt_skip_of_ne {dim : Nat} (w : Nat) (hw : w ≠ 0) :
    app1CountAt w (BaseUCom.SKIP : BaseUCom dim) = 0 := by
  show (if (0 : Nat) = w then 1 else 0) = 0
  rw [if_neg (Ne.symm hw)]

/-- **★ THE NAMED GATE AND THE COUNT AGREE.**  If a Hadamard on wire `w` occurs anywhere in `u`,
the single-qubit leaf count at `w` is positive.  So the two non-triviality measures are not two
independent hopes — one implies the other. -/
theorem app1CountAt_pos_of_uHas_H {dim : Nat} (w : Nat) :
    ∀ (u : BaseUCom dim), UHas (BaseUCom.H w) u → 0 < app1CountAt w u := by
  intro u
  induction u with
  | seq a b iha ihb =>
      intro h
      rw [uHas_seq] at h
      rcases h with h | h | h
      · exact absurd h (by simp [BaseUCom.H])
      · have := iha h; simp only [app1CountAt_seq]; omega
      · have := ihb h; simp only [app1CountAt_seq]; omega
  | app1 g q =>
      intro h
      have h' : UCom.app1 BaseUCom.U_H w = UCom.app1 g q := h
      have hq : w = q := by injection h' with _ hq
      subst hq
      show 0 < (if w = w then 1 else 0)
      rw [if_pos rfl]
      omega
  | app2 g m n =>
      intro h
      have h' : UCom.app1 BaseUCom.U_H w = UCom.app2 g m n := h
      simp at h'
  | app3 g m n p =>
      intro h
      have h' : UCom.app1 BaseUCom.U_H w = UCom.app3 g m n p := h
      simp at h'

/-- A gate present in the accumulator survives the whole fold. -/
theorem uHas_foldl_of_acc {dim : Nat} (g : BaseUCom dim) (U : Nat → BaseUCom dim) :
    ∀ (l : List Nat) (u₀ : BaseUCom dim), UHas g u₀ →
      UHas g (l.foldl (fun a k => UCom.seq a (U k)) u₀) := by
  intro l
  induction l with
  | nil => intro u₀ h; exact h
  | cons k ks ih => intro u₀ h; exact ih (UCom.seq u₀ (U k)) (Or.inr (Or.inl h))

/-- **★ A gate present in ANY visited cell survives the whole fold.**  This is what turns a
per-cell named-gate fact into a loop-level one. -/
theorem uHas_foldl_of_mem {dim : Nat} (g : BaseUCom dim) (U : Nat → BaseUCom dim) (k : Nat)
    (hg : UHas g (U k)) :
    ∀ (l : List Nat), k ∈ l → ∀ (u₀ : BaseUCom dim),
      UHas g (l.foldl (fun a j => UCom.seq a (U j)) u₀) := by
  intro l
  induction l with
  | nil => intro hk; exact absurd hk (List.not_mem_nil)
  | cons j js ih =>
      intro hk u₀
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact uHas_foldl_of_acc g U js (UCom.seq u₀ (U k)) (Or.inr (Or.inr hg))
      · exact ih hk' _

/-! ## §4. ★★★★★★ THE RULE AT THE REAL GE2021 IDEAL READ CELL

The gadget is `gIdealIQFTRead` (`GE2021IdealQFT.lean:145-153`), anchored to the shipped library by
`Bodies.idealReadBody_is_library`.

⚠ HONESTY ON THE ANCHORING.  The `GExpr` names `tLoE … tAngE` below ARE a local transcription — but
they are not TRUSTED: `idealReadBody_is_the_forRange` proves, by `rfl` against `GadgetEnv.find`,
that the library's body is exactly the `forRange` built from them.  If any of the five drifts from
the shipped gadget, that `rfl` fails. -/

/-- The term `toBaseCom` emits for a `Circ.cphase` — a five-gate `UCom` chain, NOT one gate.
Transcribed from the dedicated `.ctrl _ (.Rz _ _)` arm (`GateLangLower.lean:101-110`);
`cphase_lowersToUnitary` pins it by `rfl`, so a drift in the lowering breaks the build here. -/
noncomputable def cphaseU {dim : Nat} (cq ct kk : Nat) : BaseUCom dim :=
  let lam : ℝ := -(Real.pi / (2 : ℝ) ^ kk)
  UCom.seq (BaseUCom.Rz (lam / 2) cq)
    (UCom.seq (BaseUCom.CNOT cq ct)
      (UCom.seq (BaseUCom.Rz (-(lam / 2)) ct)
        (UCom.seq (BaseUCom.CNOT cq ct)
          (BaseUCom.Rz (lam / 2) ct))))

/-- A single controlled phase lowers to `cphaseU`. -/
theorem cphase_lowersToUnitary {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b k : GExpr) :
    LowersToUnitary aenv dim (Circ.cphase a b k) env off
      (cphaseU (off + a.eval env aenv) (off + b.eval env aenv) (k.eval env aenv)) := rfl

/-- The composite unitary of a `(forRange … cphase) ⨾ H` cell: the ladder's `foldl`, then the
closing Hadamard.  Written out as a DEFINITION rather than hidden behind an existential — the
`LoweringCert` design move (a). -/
noncomputable def phaseLadderCellU {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (tv : String) (tlo thi ctl tgt ang hq : GExpr) : BaseUCom dim :=
  UCom.seq
    ((List.range (thi.eval env aenv - tlo.eval env aenv)).foldl
      (fun a j => UCom.seq a
        (cphaseU (off + ctl.eval ((tv, tlo.eval env aenv + j) :: env) aenv)
                 (off + tgt.eval ((tv, tlo.eval env aenv + j) :: env) aenv)
                 (ang.eval ((tv, tlo.eval env aenv + j) :: env) aenv))) BaseUCom.SKIP)
    (BaseUCom.H (off + hq.eval env aenv))

/-- **★★★★★★ THE CELL `lowersToUnitary_forRange` COULD NOT REACH.**

Inner loop by the OLD rule (its cell really is one `embedU`), closing `H` by `rfl`, and the two
joined by the NEW `lowersToUnitary_seq`.  Fully parametric: no environment, offset, dimension or
`GExpr` is pinned. -/
theorem lowersToUnitary_phaseLadderCell {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (tv : String) (tlo thi ctl tgt ang hq : GExpr) :
    LowersToUnitary aenv dim
      (Circ.seq (Circ.forRange tv tlo thi (Circ.cphase ctl tgt ang)) (Circ.H hq)) env off
      (phaseLadderCellU aenv env off tv tlo thi ctl tgt ang hq) :=
  lowersToUnitary_seq
    (lowersToUnitary_forRange aenv env off tv tlo thi (Circ.cphase ctl tgt ang)
      (fun j => cphaseU (off + ctl.eval ((tv, tlo.eval env aenv + j) :: env) aenv)
                        (off + tgt.eval ((tv, tlo.eval env aenv + j) :: env) aenv)
                        (ang.eval ((tv, tlo.eval env aenv + j) :: env) aenv))
      (fun _ => rfl))
    rfl

/-- **★★★★★★ WHY M5 WAS NECESSARY, AS A THEOREM.**

`SignedLoop.lowersToUnitary_forRange` requires each cell to lower to EXACTLY ONE `Com.embedU`.  For
this cell that hypothesis is UNSATISFIABLE at every `u`, every environment and every offset — the
lowering is a `Com.useq`.  So the old rule was not merely inconvenient here; it could not be applied
at all, and `lowersToUnitary_forRange_of_cells` is not a convenience wrapper. -/
theorem phaseLadderCell_is_never_one_embedU {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (tv : String) (tlo thi ctl tgt ang hq : GExpr) (u : BaseUCom dim) :
    (Circ.seq (Circ.forRange tv tlo thi (Circ.cphase ctl tgt ang)) (Circ.H hq)).toBaseCom
        aenv dim env off ≠ some (Com.embedU u) := by
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim aenv env off
        (Circ.forRange tv tlo thi (Circ.cphase ctl tgt ang)) (Circ.H hq) _ _
        (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off
          tv tlo thi (Circ.cphase ctl tgt ang)
          (fun j => Com.embedU
            (cphaseU (off + ctl.eval ((tv, tlo.eval env aenv + j) :: env) aenv)
                     (off + tgt.eval ((tv, tlo.eval env aenv + j) :: env) aenv)
                     (ang.eval ((tv, tlo.eval env aenv + j) :: env) aenv)))
          (fun _ => rfl))
        rfl]
  simp

/-- **★ THE LADDER IS PRESENT, NOT JUST THE CLOSING `H`.**  Every visited `t` contributes a
`BaseUCom.CNOT` on the pair the `cphase` names — so a cell whose ladder ran zero times is
distinguishable from one whose ladder ran. -/
theorem uHas_phaseLadderCellU_cnot {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (tv : String) (tlo thi ctl tgt ang hq : GExpr) (j : Nat)
    (hj : j ∈ List.range (thi.eval env aenv - tlo.eval env aenv)) :
    UHas (BaseUCom.CNOT (off + ctl.eval ((tv, tlo.eval env aenv + j) :: env) aenv)
                        (off + tgt.eval ((tv, tlo.eval env aenv + j) :: env) aenv) : BaseUCom dim)
      (phaseLadderCellU aenv env off tv tlo thi ctl tgt ang hq) := by
  refine Or.inr (Or.inl ?_)
  refine uHas_foldl_of_mem _ _ j ?_ _ hj _
  exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-! ### The shipped gadget's own ASTs -/

/-- `t`'s lower bound — the 2026-07-31 cross-block repair, verbatim from the library body. -/
def tLoE : GExpr :=
  GExpr.mul (GExpr.div (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "nA"))
    (GExpr.var "nA")

/-- `t`'s upper bound. -/
def tHiE : GExpr := GExpr.add (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "i")

/-- The ladder's control wire. -/
def tCtlE : GExpr := GExpr.add (GExpr.var "expWire") (GExpr.var "t")

/-- The ladder's target wire — and, verbatim, the closing Hadamard's wire. -/
def tTgtE : GExpr :=
  GExpr.add (GExpr.var "expWire")
    (GExpr.add (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "i"))

/-- The angle index: the GAP, with no `+1` (see `GE2021IdealQFT.lean:58-65`). -/
def tAngE : GExpr :=
  GExpr.sub (GExpr.add (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "i"))
    (GExpr.var "t")

/-- ⚠ **THE ANCHOR (V5).**  The shipped gadget's body IS the `forRange` whose cell is the
`cphase ⨾ H` above — read out of `ge2021IdealQFTGadgets` by `GadgetEnv.find`, not transcribed. -/
theorem idealReadBody_is_the_forRange :
    ((FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets.find "gIdealIQFTRead").map
        (·.body))
      = some (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "wExp")
          (Circ.seq (Circ.forRange "t" tLoE tHiE (Circ.cphase tCtlE tTgtE tAngE))
            (Circ.H tTgtE))) := rfl

/-- The composite unitary of the whole one-group ladder: an outer `foldl` of `phaseLadderCellU`s. -/
noncomputable def idealReadU {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) : BaseUCom dim :=
  (List.range ((GExpr.var "wExp").eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
    (fun a k => UCom.seq a
      (phaseLadderCellU aenv (("i", (GExpr.lit 0).eval env aenv + k) :: env) off
        "t" tLoE tHiE tCtlE tTgtE tAngE tTgtE))
    BaseUCom.SKIP

/-- **★★★★★★ GE2021'S IDEAL EXPONENT READ LOWERS TO A NAMED UNITARY — at every parameter.**

Outer loop by the NEW `lowersToUnitary_forRange_of_cells` (its cell is a `useq`), each cell by
`lowersToUnitary_phaseLadderCell`.  The subject term is `Bodies.idealReadBody`, which
`Bodies.idealReadBody_is_library` and `idealReadBody_is_the_forRange` both pin to the shipped
gadget. -/
theorem idealReadBody_lowersToUnitary {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    LowersToUnitary aenv dim
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody env off
      (idealReadU aenv env off) :=
  lowersToUnitary_forRange_of_cells aenv env off "i" (GExpr.lit 0) (GExpr.var "wExp")
    (Circ.seq (Circ.forRange "t" tLoE tHiE (Circ.cphase tCtlE tTgtE tAngE)) (Circ.H tTgtE))
    (fun k => phaseLadderCellU aenv (("i", (GExpr.lit 0).eval env aenv + k) :: env) off
      "t" tLoE tHiE tCtlE tTgtE tAngE tTgtE)
    (fun k => lowersToUnitary_phaseLadderCell aenv
      (("i", (GExpr.lit 0).eval env aenv + k) :: env) off "t" tLoE tHiE tCtlE tTgtE tAngE tTgtE)

/-! ### §4b. THE NAMED GATE, AT A CONCRETE WIRE

`readEnvToy` is `GE2021Paper.fullEnvG` — the environment the shipped program is actually
instantiated at (`wExp = 2`, `expWire = 400`, `nA = 4`, `numMults = 3`, `recBase = 500`) — with the
gadget's own group index `m` bound to `1`, the value the enclosing `gIdealIQFT` loop supplies for
the second exponent group.  Those five numbers are not prose: `readEnvToy_schedule` reads them back
out by `rfl`. -/

/-- The toy schedule, plus the group index the caller binds. -/
def readEnvToy : VarEnv := ("m", 1) :: FormalRV.Shor.Program.GE2021Paper.fullEnvG

/-- ⚠ **THE SCHEDULE, READ BACK OUT (V3/V5).**  Every number the section header quotes, plus the
group index this module binds, checked against `GE2021Paper.fullEnvG` by `rfl`. -/
theorem readEnvToy_schedule :
    (GExpr.var "wExp").eval readEnvToy [] = 2
      ∧ (GExpr.var "expWire").eval readEnvToy [] = 400
      ∧ (GExpr.var "nA").eval readEnvToy [] = 4
      ∧ (GExpr.var "numMults").eval readEnvToy [] = 3
      ∧ (GExpr.var "recBase").eval readEnvToy [] = 500
      ∧ (GExpr.var "m").eval readEnvToy [] = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The outer loop runs `wExp = 2` times here — NOT zero.  (V2.) -/
theorem readEnvToy_outer_trips : (GExpr.var "wExp").eval readEnvToy [] = 2 := rfl

/-- …and the inner ladder of the FIRST cell runs twice as well, so the cell is a genuine
`cphase ⨾ H` and not a bare `H`.  (V2, inner loop.) -/
theorem readEnvToy_inner_trips :
    tHiE.eval (("i", 0) :: readEnvToy) [] - tLoE.eval (("i", 0) :: readEnvToy) [] = 2 := rfl

/-- The closing Hadamard of the first cell sits on wire `expWire + (m·wExp + i) = 400 + 2 = 402`. -/
theorem readEnvToy_H_wire : 0 + tTgtE.eval (("i", (0 : Nat) + 0) :: readEnvToy) [] = 402 := rfl

/-- **★★★★★★ THE UNITARY CONTAINS A NAMED GATE — `BaseUCom.H 402`.**

Per V7 this is what the claim rests on: not a `useq` head, not `≠ SKIP`, but a specific Hadamard on
a specific wire, reached through the fold by `uHas_foldl_of_mem`. -/
theorem idealReadToy_contains_H (dim : Nat) :
    UHas (BaseUCom.H 402 : BaseUCom dim) (idealReadU [] readEnvToy 0) := by
  have hcell : UHas (BaseUCom.H 402 : BaseUCom dim)
      (phaseLadderCellU [] (("i", (GExpr.lit 0).eval readEnvToy [] + 0) :: readEnvToy) 0
        "t" tLoE tHiE tCtlE tTgtE tAngE tTgtE) :=
    Or.inr (Or.inr (rfl : (BaseUCom.H 402 : BaseUCom dim) = BaseUCom.H 402))
  exact uHas_foldl_of_mem _ _ 0 hcell (List.range 2) (List.mem_range.mpr (by omega)) _

/-- **★★★★★ AND THE LADDER IS THERE TOO — `BaseUCom.CNOT 400 402`.**

The closing Hadamard alone would also be there if the inner `cphase` loop ran ZERO times.  This
names a gate that only the ladder can supply: the `t = 0` controlled phase's CNOT, control
`expWire + t = 400`, target `expWire + (m·wExp + i) = 402`.  So neither loop is degenerate. -/
theorem idealReadToy_contains_CNOT (dim : Nat) :
    UHas (BaseUCom.CNOT 400 402 : BaseUCom dim) (idealReadU [] readEnvToy 0) := by
  have htrips :
      tHiE.eval (("i", (GExpr.lit 0).eval readEnvToy [] + 0) :: readEnvToy) []
        - tLoE.eval (("i", (GExpr.lit 0).eval readEnvToy [] + 0) :: readEnvToy) [] = 2 := rfl
  have hj : (0 : Nat) ∈ List.range
      (tHiE.eval (("i", (GExpr.lit 0).eval readEnvToy [] + 0) :: readEnvToy) []
        - tLoE.eval (("i", (GExpr.lit 0).eval readEnvToy [] + 0) :: readEnvToy) []) := by
    rw [htrips]; exact List.mem_range.mpr (by omega)
  have hcell0 := uHas_phaseLadderCellU_cnot (dim := dim) []
    (("i", (GExpr.lit 0).eval readEnvToy [] + 0) :: readEnvToy) 0
    "t" tLoE tHiE tCtlE tTgtE tAngE tTgtE 0 hj
  have hcell : UHas (BaseUCom.CNOT 400 402 : BaseUCom dim)
      (phaseLadderCellU [] (("i", (GExpr.lit 0).eval readEnvToy [] + 0) :: readEnvToy) 0
        "t" tLoE tHiE tCtlE tTgtE tAngE tTgtE) := hcell0
  exact uHas_foldl_of_mem _ _ 0 hcell (List.range 2) (List.mem_range.mpr (by omega)) _

/-- …and the COUNT at that wire is positive, which the empty-range control below is not. -/
theorem idealReadToy_app1Count_pos (dim : Nat) :
    0 < app1CountAt 402 (idealReadU [] readEnvToy 0 : BaseUCom dim) :=
  app1CountAt_pos_of_uHas_H 402 _ (idealReadToy_contains_H dim)

/-! ## §5. ★★★★★★ THE THREE ATTRIBUTABLE CONTROLS -/

/-- **CONTROL 1 (V2) — the SAME theorem at a ZERO-TRIP outer loop produces `SKIP`.**

`readEnvDegenerate` shadows `wExp` with `0`; `toBaseCom`'s `forRange` fold is seeded at
`some Com.cskip`, so the body is never visited and the whole gadget lowers to `BaseUCom.SKIP`, whose
`uc_eval` is the identity at every `0 < dim`. -/
def readEnvDegenerate : VarEnv := ("wExp", 0) :: readEnvToy

theorem readEnvDegenerate_outer_trips : (GExpr.var "wExp").eval readEnvDegenerate [] = 0 := rfl

theorem idealReadDegenerate_lowers_to_skip (dim : Nat) :
    LowersToUnitary [] dim
      FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody readEnvDegenerate 0
      (BaseUCom.SKIP : BaseUCom dim) :=
  idealReadBody_lowersToUnitary [] readEnvDegenerate 0

/-- **★ …AND THE CONTROL FAILS FOR THE STATED REASON.**  No `H 402` anywhere, and the count at
that wire is `0` — so `idealReadToy_contains_H` is discharged by the LOOP RUNNING, not by the shape
of the statement.  (`BaseUCom.SKIP = UCom.app1 U_I 0` is a real gate, so `≠ SKIP`-style
non-triviality would have been satisfied here too; that is why neither is used.) -/
theorem idealReadDegenerate_has_no_H (dim : Nat) :
    ¬ UHas (BaseUCom.H 402 : BaseUCom dim) BaseUCom.SKIP
      ∧ app1CountAt 402 (BaseUCom.SKIP : BaseUCom dim) = 0 := by
  refine ⟨?_, app1CountAt_skip_of_ne 402 (by omega)⟩
  intro h
  have h' : (BaseUCom.H 402 : BaseUCom dim) = UCom.app1 BaseUCom.U_I 0 := h
  injection h' with _ hq
  omega

/-- …and no ladder either: the degenerate lowering has no `CNOT` at all. -/
theorem idealReadDegenerate_has_no_CNOT (dim : Nat) :
    ¬ UHas (BaseUCom.CNOT 400 402 : BaseUCom dim) BaseUCom.SKIP := by
  intro h
  have h' : (BaseUCom.CNOT 400 402 : BaseUCom dim) = UCom.app1 BaseUCom.U_I 0 := h
  simp [BaseUCom.CNOT] at h'

/-- **CONTROL 2 — the extractor cannot swallow a `Com.meas`**, so `lowersToUnitary_seq`'s
hypotheses are UNSATISFIABLE when either half measures.  Reduction to
`comUnitary_refuses_measurement` (`SignedCircBridge.lean:170`). -/
theorem seq_rule_cannot_swallow_meas {dim : Nat} (n : Nat) (a b : BaseCom dim) (u : BaseUCom dim) :
    comUnitary (Com.useq (Com.meas n a b) (Com.embedU u)) = none :=
  comUnitary_refuses_measurement n a b u

/-- A `useq` whose RIGHT half has no composite unitary has none either. -/
theorem comUnitary_useq_right_none {dim : Nat} (x y : BaseCom dim) (hy : comUnitary y = none) :
    comUnitary (Com.useq x y) = none := by
  show (match comUnitary x, comUnitary y with
        | some ua, some ub => some (UCom.seq ua ub)
        | _, _ => none) = none
  rw [hy]
  cases comUnitary x <;> rfl

/-- **★ CONTROL 2, AT PROGRAM TEXT — the seq rule REFUSES a BARE `Circ.measure` IN TAIL POSITION.**

⚠ **CORRECTED 2026-08-03 — the previous docstring here was FALSE.**  It claimed this subject term is
"the exact shape the SHIPPED (semi-classical) sibling read has … `… ⨾ H ⨾ mzRecord`".  It is not.
`Circ.mzRecord q rec = .seq (.measure q q) (.cif q (.CX q rec ⨾ .X q))` (`GateLang.lean:222-223`),
so its measurement sits at the HEAD of an inner `seq`, and `∃ a c, Circ.mzRecord q rec =
Circ.seq a (Circ.measure … c)` is refutable — see `mzRecord_is_not_a_measured_tail` in §5b.

What this theorem covers is exactly what it says: a bare `Circ.measure` in tail position.  The
SHIPPED read is handled for real, and by its own shape, in §5b
(`lowersToUnitary_refuses_scReadCell`, `scReadBody_never_lowersToUnitary`). -/
theorem lowersToUnitary_seq_refuses_measured_tail {dim : Nat} (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (a : Circ) (q c : GExpr) (u : BaseUCom dim) :
    ¬ LowersToUnitary aenv dim (Circ.seq a (Circ.measure q c)) env off u := by
  intro h
  unfold LowersToUnitary at h
  have hmeas : (Circ.measure q c).toBaseCom aenv dim env off
      = some (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip) := rfl
  cases ha : a.toBaseCom aenv dim env off with
  | none =>
      have hnone : (Circ.seq a (Circ.measure q c)).toBaseCom aenv dim env off = none := by
        show (match a.toBaseCom aenv dim env off,
                (Circ.measure q c).toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y)
              | _, _ => none) = none
        rw [ha]
      rw [hnone] at h
      simp at h
  | some x =>
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim aenv env off a
            (Circ.measure q c) x _ ha hmeas, Option.bind_some,
          comUnitary_useq_right_none x _ (comUnitary_meas _ _ _)] at h
      simp at h

/-! ## §5b. ★★★★★★ THE SHIPPED SEMI-CLASSICAL READ, BY ITS OWN SHAPE

§5's `lowersToUnitary_seq_refuses_measured_tail` is about `Circ.seq a (Circ.measure q c)`, and the
shipped read does NOT have that shape.  Everything here is about the shape it DOES have, with the
`Circ`-level shape facts (`mzRecord_is_a_measured_head`, `scReadBody_is_the_forRange`) proved by
`rfl` rather than asserted:

* `Circ.mzRecord` measures at the HEAD of an inner `seq` (`mzRecord_is_a_measured_head`), and is
  provably not a measured tail (`mzRecord_is_not_a_measured_tail`);
* so the refusal has to travel OUTWARDS through two `seq`s — which is what `lowersToUnitary_seq_inv`,
  the converse of §1's `lowersToUnitary_seq`, is for;
* and it has to survive the enclosing `forRange`, which is
  `lowersToUnitary_forRange_refuses_of_cell`. -/

/-- A `useq` whose LEFT half has no composite unitary has none either — the twin of
`comUnitary_useq_right_none`.  With both, CONTROL 2's "when EITHER half measures" is a proved
statement and not prose. -/
theorem comUnitary_useq_left_none {dim : Nat} (x y : BaseCom dim) (hx : comUnitary x = none) :
    comUnitary (Com.useq x y) = none := by
  show (match comUnitary x, comUnitary y with
        | some ua, some ub => some (UCom.seq ua ub)
        | _, _ => none) = none
  rw [hx]

/-- **★★★★★ SEQ INVERSION — the converse of §1's `lowersToUnitary_seq`.**

If `Circ.seq a b` lowers to a unitary then BOTH halves do, separately.  This is what lets a refusal
at a nested subterm travel outwards: the shipped read's `mzRecord` sits two `seq`s down from the
cell's root, so no single-level lemma reaches it. -/
theorem lowersToUnitary_seq_inv {dim : Nat} {aenv : ArrEnv} {env : VarEnv} {off : Nat}
    {a b : Circ} {u : BaseUCom dim} (h : LowersToUnitary aenv dim (Circ.seq a b) env off u) :
    (∃ ua : BaseUCom dim, LowersToUnitary aenv dim a env off ua)
      ∧ (∃ ub : BaseUCom dim, LowersToUnitary aenv dim b env off ub) := by
  unfold LowersToUnitary at h
  rw [show (Circ.seq a b).toBaseCom aenv dim env off
        = (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
           | some x, some y => some (Com.useq x y)
           | _, _ => none) from rfl] at h
  cases ha : a.toBaseCom aenv dim env off with
  | none => rw [ha] at h; simp at h
  | some x =>
      cases hb : b.toBaseCom aenv dim env off with
      | none => rw [ha, hb] at h; simp at h
      | some y =>
          rw [ha, hb, Option.bind_some,
              show comUnitary (Com.useq x y)
                = (match comUnitary x, comUnitary y with
                   | some ua, some ub => some (UCom.seq ua ub)
                   | _, _ => none) from rfl] at h
          cases hcx : comUnitary x with
          | none => rw [hcx] at h; simp at h
          | some ux =>
              cases hcy : comUnitary y with
              | none => rw [hcx, hcy] at h; simp at h
              | some uy =>
                  refine ⟨⟨ux, ?_⟩, ⟨uy, ?_⟩⟩
                  · show (a.toBaseCom aenv dim env off).bind comUnitary = some ux
                    rw [ha, Option.bind_some, hcx]
                  · show (b.toBaseCom aenv dim env off).bind comUnitary = some uy
                    rw [hb, Option.bind_some, hcy]

/-- A `Circ.seq` whose RIGHT half never lowers to a unitary never lowers to one either. -/
theorem lowersToUnitary_seq_refuses_of_right {dim : Nat} {aenv : ArrEnv} {env : VarEnv} {off : Nat}
    {a b : Circ} (hb : ∀ w : BaseUCom dim, ¬ LowersToUnitary aenv dim b env off w)
    (u : BaseUCom dim) : ¬ LowersToUnitary aenv dim (Circ.seq a b) env off u :=
  fun h => (lowersToUnitary_seq_inv h).2.elim (fun ub hub => hb ub hub)

/-- …and the LEFT twin. -/
theorem lowersToUnitary_seq_refuses_of_left {dim : Nat} {aenv : ArrEnv} {env : VarEnv} {off : Nat}
    {a b : Circ} (ha : ∀ w : BaseUCom dim, ¬ LowersToUnitary aenv dim a env off w)
    (u : BaseUCom dim) : ¬ LowersToUnitary aenv dim (Circ.seq a b) env off u :=
  fun h => (lowersToUnitary_seq_inv h).1.elim (fun ua hua => ha ua hua)

/-- A bare `Circ.measure` never lowers to a unitary (`GateLangLower.lean:78`). -/
theorem lowersToUnitary_refuses_measure {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q c : GExpr) (u : BaseUCom dim) :
    ¬ LowersToUnitary aenv dim (Circ.measure q c) env off u := by
  intro h
  unfold LowersToUnitary at h
  rw [show (Circ.measure q c).toBaseCom aenv dim env off
        = some (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip) from rfl,
      Option.bind_some, comUnitary_meas] at h
  simp at h

/-- ⚠ **THE `rfl` ANCHOR ON `mzRecord`'s ACTUAL SHAPE — the measurement is a HEAD, not a tail.**

`GateLang.lean:222-223`.  Read out here rather than asserted in prose, because the prose got it
wrong once already. -/
theorem mzRecord_is_a_measured_head (q rec : GExpr) :
    Circ.mzRecord q rec
      = Circ.seq (Circ.measure q q) (Circ.cif q (Circ.seq (Circ.CX q rec) (Circ.X q))) := rfl

/-- **★ NAMED REFUTATION (2026-08-03).**  `Circ.mzRecord` is NOT of the form
`Circ.seq _ (Circ.measure _ _)`, at any arguments — so §5's measured-TAIL control never applied to
it, and the docstring that said it did was false.  The right half of `mzRecord`'s `seq` is a
`Circ.cif`, a different constructor. -/
theorem mzRecord_is_not_a_measured_tail (q rec : GExpr) :
    ∀ (a : Circ) (c d : GExpr), Circ.mzRecord q rec ≠ Circ.seq a (Circ.measure c d) := by
  intro a c d h
  rw [mzRecord_is_a_measured_head] at h
  injection h with _ h2
  exact Circ.noConfusion h2

/-- **★ CONTROL 2', THE SHAPE THAT WAS MISSING — the seq rule refuses a measured HEAD.**

`Circ.seq (Circ.measure q c) b` is `mzRecord`'s own shape (with `b` the recording `cif`), so this
is the arm the shipped read actually exercises. -/
theorem lowersToUnitary_seq_refuses_measured_head {dim : Nat} (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (q c : GExpr) (b : Circ) (u : BaseUCom dim) :
    ¬ LowersToUnitary aenv dim (Circ.seq (Circ.measure q c) b) env off u :=
  lowersToUnitary_seq_refuses_of_left
    (fun w => lowersToUnitary_refuses_measure aenv env off q c w) u

/-- **★★★★★ `Circ.mzRecord` NEVER LOWERS TO A UNITARY**, at any wires, environment or offset.

Two independent reasons, both live: `CircBaseComBridge.mzRecord_toBaseCom` (an `rfl`) shows the
lowering is `Com.useq (Com.meas …) (Com.meas … )` — the head `measure` and the recording `cif` each
emit one.  Proved here through the head; either would do. -/
theorem lowersToUnitary_refuses_mzRecord {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr) (u : BaseUCom dim) :
    ¬ LowersToUnitary aenv dim (Circ.mzRecord q rec) env off u := by
  rw [mzRecord_is_a_measured_head]
  exact lowersToUnitary_seq_refuses_measured_head aenv env off q q _ u

/-- **★ …AND SO DOES THE CLASSICALLY-CONTROLLED PHASE.**  `Circ.cphaseC c b k = .cif c (.Rz b k)`
lowers to a `Com.meas` (`CircBaseComBridge.cphaseC_toBaseCom`), where the ideal read's coherent
`Circ.cphase = .ctrl c (.Rz b k)` lowers to a single `Com.embedU` (`cphase_lowersToUnitary`, §4).

⚠ That is a constructor difference, not the ONLY difference: the two ladders also disagree on their
wire expressions — `tCtlE = expWire + t` against `scLadder`'s `recBase + t` (a live qubit versus a
record slot), and `tTgtE = expWire + (m·wExp + i)` against `expWire + i`.  Nothing in this module
claims the gadgets differ in one constructor alone; compare §4's ASTs with §5c's directly. -/
theorem lowersToUnitary_refuses_cphaseC {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c b k : GExpr) (u : BaseUCom dim) :
    ¬ LowersToUnitary aenv dim (Circ.cphaseC c b k) env off u := by
  intro h
  unfold LowersToUnitary at h
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.cphaseC_toBaseCom dim aenv env off c b k,
      Option.bind_some, comUnitary_meas] at h
  simp at h

/-- **★★★★★★ THE SHIPPED READ CELL — `ladder ⨾ H ⨾ mzRecord` — NEVER LOWERS TO A UNITARY.**

`⨾` is `infixr` (`GateLang.lean:195`), so this term is `seq ladder (seq (H hw) (mzRecord q rec))`:
the refusal has to climb TWO `seq`s from the `mzRecord`, which `lowersToUnitary_seq_inv` supplies.
Parametric in the ladder — it does not even matter that the ladder measures too. -/
theorem lowersToUnitary_refuses_scReadCell {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (ladder : Circ) (hw q rec : GExpr) (u : BaseUCom dim) :
    ¬ LowersToUnitary aenv dim
        (Circ.seq ladder (Circ.seq (Circ.H hw) (Circ.mzRecord q rec))) env off u :=
  lowersToUnitary_seq_refuses_of_right
    (fun w => lowersToUnitary_seq_refuses_of_right
      (fun w' => lowersToUnitary_refuses_mzRecord aenv env off q rec w') w) u

/-! ### The refusal survives the enclosing loop -/

/-- Once the accumulator has no composite unitary, no later cell can rescue it. -/
theorem comUnitary_foldl_useq_none_of_acc {dim : Nat} (cell : Nat → BaseCom dim) :
    ∀ (l : List Nat) (c₀ : BaseCom dim), comUnitary c₀ = none →
      comUnitary (l.foldl (fun a k => Com.useq a (cell k)) c₀) = none := by
  intro l
  induction l with
  | nil => intro c₀ h; exact h
  | cons k ks ih =>
      intro c₀ h
      exact ih (Com.useq c₀ (cell k)) (comUnitary_useq_left_none c₀ (cell k) h)

/-- **★ ONE measured cell kills the whole fold** — the negative twin of `uHas_foldl_of_mem`. -/
theorem comUnitary_foldl_useq_none_of_mem {dim : Nat} (cell : Nat → BaseCom dim) (k : Nat)
    (hk : comUnitary (cell k) = none) :
    ∀ (l : List Nat), k ∈ l → ∀ (c₀ : BaseCom dim),
      comUnitary (l.foldl (fun a j => Com.useq a (cell j)) c₀) = none := by
  intro l
  induction l with
  | nil => intro hm; exact absurd hm (List.not_mem_nil)
  | cons j js ih =>
      intro hm c₀
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact comUnitary_foldl_useq_none_of_acc cell js (Com.useq c₀ (cell k))
          (comUnitary_useq_right_none c₀ (cell k) hk)
      · exact ih hm' _

/-- **★★★★★★ A `forRange` WHOSE BODY REFUSES AT A VISITED INDEX NEVER LOWERS TO A UNITARY.**

The negative twin of `lowersToUnitary_forRange_of_cells`, and it needs the same `Option.get` move:
`hsome` says the body LOWERS at every index — a measured body does lower, to a `Com.meas` — while
`hbad` says the `k`-th visit has no composite unitary.

⚠ `hk` is load-bearing, not decoration.  An EMPTY range lowers to `Com.cskip`, hence to
`BaseUCom.SKIP`, whatever the body is (V2), so this statement is false without it —
`scReadDegenerate_lowers_to_skip` below is the counterexample, at the shipped read itself. -/
theorem lowersToUnitary_forRange_refuses_of_cell {dim : Nat} (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (v : String) (lo hi : GExpr) (b : Circ) (k : Nat)
    (hk : k ∈ List.range (hi.eval env aenv - lo.eval env aenv))
    (hsome : ∀ j, (b.toBaseCom aenv dim ((v, lo.eval env aenv + j) :: env) off).isSome = true)
    (hbad : ∀ w : BaseUCom dim,
      ¬ LowersToUnitary aenv dim b ((v, lo.eval env aenv + k) :: env) off w)
    (u : BaseUCom dim) :
    ¬ LowersToUnitary aenv dim (Circ.forRange v lo hi b) env off u := by
  intro h
  unfold LowersToUnitary at h
  have hbody : ∀ j, b.toBaseCom aenv dim ((v, lo.eval env aenv + j) :: env) off
      = some ((b.toBaseCom aenv dim ((v, lo.eval env aenv + j) :: env) off).get (hsome j)) :=
    fun j => (Option.some_get (hsome j)).symm
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
        dim aenv env off v lo hi b
        (fun j => (b.toBaseCom aenv dim ((v, lo.eval env aenv + j) :: env) off).get (hsome j))
        hbody,
      Option.bind_some] at h
  have hnone : comUnitary
      ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hsome k)) = none := by
    cases hc : comUnitary
        ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hsome k)) with
    | none => rfl
    | some w =>
        refine absurd ?_ (hbad w)
        show (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).bind comUnitary = some w
        rw [hbody k, Option.bind_some, hc]
  rw [comUnitary_foldl_useq_none_of_mem _ k hnone _ hk Com.cskip] at h
  simp at h

/-! ### §5c. THE SHIPPED SIBLING'S OWN AST, READ OUT OF THE LIBRARY

The GE2021 program's recycled read is gadget `gExpWindowRead` (`GE2021Paper.lean:495-505`).  The two
definitions below are a transcription; `scReadBody_is_the_forRange` proves by `rfl` against
`GadgetEnv.find` that the transcription IS the shipped body, so a drift breaks the build. -/

/-- The shipped read's phase ladder: `forRange "t"` of CLASSICALLY controlled phases. -/
def scLadder : Circ :=
  Circ.forRange "t"
    (GExpr.mul (GExpr.div (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "nA"))
      (GExpr.var "nA"))
    (GExpr.add (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "i"))
    (Circ.cphaseC (GExpr.add (GExpr.var "recBase") (GExpr.var "t"))
      (GExpr.add (GExpr.var "expWire") (GExpr.var "i"))
      (GExpr.sub (GExpr.add (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")) (GExpr.var "i"))
        (GExpr.var "t")))

/-- The shipped read's per-bit CELL: ladder, closing `H`, then `mzRecord`. -/
def scReadCell : Circ :=
  Circ.seq scLadder
    (Circ.seq (Circ.H (GExpr.add (GExpr.var "expWire") (GExpr.var "i")))
      (Circ.mzRecord (GExpr.add (GExpr.var "expWire") (GExpr.var "i"))
        (GExpr.add
          (GExpr.add (GExpr.var "recBase") (GExpr.mul (GExpr.var "m") (GExpr.var "wExp")))
          (GExpr.var "i"))))

/-- ⚠ **THE ANCHOR (V5) FOR THE SHIPPED SIBLING** — `gExpWindowRead`'s body IS
`forRange "i" 0 wExp scReadCell`, by `rfl` against the shipped `GadgetEnv`. -/
theorem scReadBody_is_the_forRange :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gExpWindowRead").map (·.body))
      = some (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "wExp") scReadCell) := rfl

/-- …and the cell LOWERS (to a measured `BaseCom`), which is what
`lowersToUnitary_forRange_refuses_of_cell`'s `hsome` needs. -/
theorem scReadCell_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (scReadCell.toBaseCom aenv dim env off).isSome = true :=
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq_isSome dim aenv env off _ _
    (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_isSome_of_body
      dim aenv env off _ _ _ _
      (fun j => FormalRV.Shor.ProgramAdapters.CircBaseComBridge.cphaseC_toBaseCom_isSome
        dim aenv (("t", _ + j) :: env) off _ _ _))
    (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq_isSome dim aenv env off _ _ rfl
      (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.mzRecord_toBaseCom_isSome
        dim aenv env off _ _))

/-- **★★★★★★ THE SHIPPED SEMI-CLASSICAL READ HAS NO COMPOSITE UNITARY** — at every environment
whose `wExp` is nonzero, every array environment and every offset.

§5's docstring used to assert that the shipped read was already covered, by the measured-TAIL
control.  It was not: `mzRecord_is_not_a_measured_tail`.  This proves the refusal for real, from the
shape `scReadBody_is_the_forRange` reads out of the library. -/
theorem scReadBody_never_lowersToUnitary {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hpos : 0 < (GExpr.var "wExp").eval env aenv) (u : BaseUCom dim) :
    ¬ LowersToUnitary aenv dim
        (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "wExp") scReadCell) env off u := by
  refine lowersToUnitary_forRange_refuses_of_cell aenv env off "i" (GExpr.lit 0)
    (GExpr.var "wExp") scReadCell 0 ?_ (fun j => scReadCell_toBaseCom_isSome dim aenv _ off) ?_ u
  · have h0 : (GExpr.lit 0).eval env aenv = 0 := rfl
    exact List.mem_range.mpr (by rw [h0]; omega)
  · intro w
    exact lowersToUnitary_refuses_scReadCell aenv _ off scLadder _ _ _ w

/-- **★ THE ATTRIBUTABLE CONTROL FOR `hpos` / `hk` (V2) — and it FIRES.**

At `readEnvDegenerate` (`wExp` shadowed to `0`) the SAME shipped read body lowers to
`BaseUCom.SKIP`, measurements and all: `toBaseCom`'s `forRange` fold is seeded at `some Com.cskip`
and never visits the cell.  So `scReadBody_never_lowersToUnitary` is discharged by the loop RUNNING,
and `lowersToUnitary_forRange_refuses_of_cell`'s `hk` is not decoration — the statement is false
without it, and this is the counterexample. -/
theorem scReadDegenerate_lowers_to_skip (dim : Nat) :
    LowersToUnitary [] dim (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "wExp") scReadCell)
      readEnvDegenerate 0 (BaseUCom.SKIP : BaseUCom dim) := rfl

/-- **★★★★★★ THE TWO SIBLINGS SEPARATE, AT THE SAME SCHEDULE.**

The ideal read lowers to the named unitary `idealReadU`; the shipped semi-classical read lowers to
NO unitary at all.  Both at `readEnvToy`, and both subject terms are read out of their shipped
gadget libraries by `GadgetEnv.find` (`Bodies.idealReadBody_is_library` together with
`idealReadBody_is_the_forRange`; `scReadBody_is_the_forRange`).  So §4's headline is a fact about
the coherent `Circ.cphase`/`Circ.H` read specifically, and not something the rail would have handed
out for the recycled read as well. -/
theorem ideal_lowers_but_shipped_does_not (dim : Nat) :
    LowersToUnitary [] dim
        FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody readEnvToy 0
        (idealReadU [] readEnvToy 0)
      ∧ ∀ u : BaseUCom dim,
          ¬ LowersToUnitary [] dim
              (Circ.forRange "i" (GExpr.lit 0) (GExpr.var "wExp") scReadCell) readEnvToy 0 u :=
  ⟨idealReadBody_lowersToUnitary [] readEnvToy 0,
    fun u => scReadBody_never_lowersToUnitary [] readEnvToy 0
      (by rw [readEnvToy_outer_trips]; omega) u⟩

/-- **CONTROL 3 (V6) — the anti-vacuity clause is DISCHARGED, not declared.**

The three facts a reader has to check are collected in one statement: the subject term is the
library's, the outer loop runs, and the resulting unitary carries a named gate. -/
theorem idealRead_antiVacuity_discharged (dim : Nat) :
    ((FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTGadgets.find "gIdealIQFTRead").map
        (·.body))
      = some FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody
    ∧ 0 < (GExpr.var "wExp").eval readEnvToy []
    ∧ LowersToUnitary [] dim
        FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody readEnvToy 0
        (idealReadU [] readEnvToy 0)
    ∧ UHas (BaseUCom.H 402 : BaseUCom dim) (idealReadU [] readEnvToy 0)
    ∧ UHas (BaseUCom.CNOT 400 402 : BaseUCom dim) (idealReadU [] readEnvToy 0) :=
  ⟨FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies.idealReadBody_is_library,
    by rw [readEnvToy_outer_trips]; omega,
    idealReadBody_lowersToUnitary [] readEnvToy 0,
    idealReadToy_contains_H dim,
    idealReadToy_contains_CNOT dim⟩

#verify_clean lowersToUnitary_seq
#verify_clean lowersToUnitary_seq_channel
#verify_clean comUnitary_foldl_useq_of_cells
#verify_clean comUnitary_foldr_useq_of_cells
#verify_clean lowersToUnitary_forRange_of_body
#verify_clean lowersToUnitary_forRange_of_cells
#verify_clean lowersToUnitary_forRangeH_of_body
#verify_clean lowersToUnitary_forRangeDown_of_body
#verify_clean uHas_seq
#verify_clean uHas_self
#verify_clean app1CountAt_seq
#verify_clean app1CountAt_H_self
#verify_clean app1CountAt_skip_of_ne
#verify_clean app1CountAt_pos_of_uHas_H
#verify_clean uHas_foldl_of_acc
#verify_clean uHas_foldl_of_mem
#verify_clean cphase_lowersToUnitary
#verify_clean lowersToUnitary_phaseLadderCell
#verify_clean phaseLadderCell_is_never_one_embedU
#verify_clean uHas_phaseLadderCellU_cnot
#verify_clean idealReadBody_is_the_forRange
#verify_clean idealReadBody_lowersToUnitary
#verify_clean readEnvToy_outer_trips
#verify_clean readEnvToy_inner_trips
#verify_clean readEnvToy_H_wire
#verify_clean readEnvToy_schedule
#verify_clean idealReadToy_contains_H
#verify_clean idealReadToy_contains_CNOT
#verify_clean idealReadToy_app1Count_pos
#verify_clean readEnvDegenerate_outer_trips
#verify_clean idealReadDegenerate_lowers_to_skip
#verify_clean idealReadDegenerate_has_no_H
#verify_clean idealReadDegenerate_has_no_CNOT
#verify_clean seq_rule_cannot_swallow_meas
#verify_clean comUnitary_useq_right_none
#verify_clean lowersToUnitary_seq_refuses_measured_tail
#verify_clean comUnitary_useq_left_none
#verify_clean lowersToUnitary_seq_inv
#verify_clean lowersToUnitary_seq_refuses_of_right
#verify_clean lowersToUnitary_seq_refuses_of_left
#verify_clean lowersToUnitary_refuses_measure
#verify_clean mzRecord_is_a_measured_head
#verify_clean mzRecord_is_not_a_measured_tail
#verify_clean lowersToUnitary_seq_refuses_measured_head
#verify_clean lowersToUnitary_refuses_mzRecord
#verify_clean lowersToUnitary_refuses_cphaseC
#verify_clean lowersToUnitary_refuses_scReadCell
#verify_clean comUnitary_foldl_useq_none_of_acc
#verify_clean comUnitary_foldl_useq_none_of_mem
#verify_clean lowersToUnitary_forRange_refuses_of_cell
#verify_clean scReadBody_is_the_forRange
#verify_clean scReadCell_toBaseCom_isSome
#verify_clean scReadBody_never_lowersToUnitary
#verify_clean scReadDegenerate_lowers_to_skip
#verify_clean ideal_lowers_but_shipped_does_not
#verify_clean idealRead_antiVacuity_discharged

end FormalRV.Shor.ProgramAdapters.SignedBasis
