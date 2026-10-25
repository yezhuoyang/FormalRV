/-
  **THE `.embed` / STRAIGHT-LINE TRANSPORT, UPGRADED FROM `pureOf` TO `OuterRelabel`.**

  ⚠⚠⚠ **THIS DOES NOT CLOSE (G2-2), AND §Z BELOW PROVES IT DOES NOT REACH `modMulMCP`.**
  `ProgramRow.lean:1223` names (G2-2) as "generalise to a fragment CLOSED UNDER `.embed`".  Every
  theorem here still carries `hfrag : straightLine b = true`, and `straightLine` REJECTS `.embed`.
  `modMulMCP`'s elaboration is `Circ.seq _ (Circ.seq (Circ.embed _ _) _)` (`Proof.lean:7733`), so
  §Z's `modMulMCP_shape_is_never_straightLine` shows the `hfrag` slot at that body is a proof of
  `false = true` — **unsatisfiable at exactly the circuit (G2-2) is about.**  The fragment-closure
  repair IS the residual.  What is genuinely delivered below is the diagonal->pair upgrade, which
  is real and reusable but is a different, smaller result.

  `CircTwoRailBridge`'s `straightLine_c_eval_pureOf` / `embed_c_eval_pureOf` are DIAGONAL — they
  speak only about `pureOf dim f`. The Σ lift in `WorkBandLinearity` needs the off-diagonal PAIRS.
  These are their pair-level twins, ∀-offset.

  ★ **IT IS NOT NEW MATHEMATICS, AND THE REASON IS STRUCTURAL.** `straightLine_collapses`
  (`CircBaseComGateFragment.lean:705`) concludes `BaseCom.c_equiv`, and `c_equiv` is
  `c_eval c₁ = c_eval c₂` — FUNCTION equality. So `congrFun` fires at ANY density matrix, not only
  at a `pureOf`. **The `pureOf` restriction was never in the transport; it was only in the leaf
  lemma cited afterwards.** Swap that one leaf and the whole proof carries verbatim:
  `c_eval_embedU_pureOf` → `MeasuredStageCoherence.embedU_toUCom_outer` (which is the same algebra
  through `conj_outer_product₂` instead of `conj_outer_product`). That leaf is ALREADY
  `outerRelabel_embedU_gate`'s leaf, so the pair rail and the two-rail bridge were one identifier
  apart.

  ★ NOTHING WAS TRADED AWAY: `straightLine_c_eval_pureOf_recovered` and
  `embed_c_eval_pureOf_recovered` re-derive the EXACT shipped statements as one-line corollaries.

  ⚠ **AND THE UPGRADE IS STRICT, NOT cosmetic** — `outerRelabel_strictly_stronger_than_pureOf`
  exhibits the full-dephasing channel `Com.meas q cskip cskip`, which satisfies the `pureOf`
  conclusion with relabel `id` and REFUTES `OuterRelabel _ _ id`. So `OuterRelabel` does NOT follow
  from the diagonal form, and this file is doing real work.

  Controls also shipped: `embed_hypotheses_inhabited` / `embed_transport_fires` (the hypothesis
  bundle is satisfiable and the theorem fires on a concrete `@ shift(4) (CX 0 1)` at dim 16, ambient
  offset 3), `outerRelabel_is_genuinely_off_diagonal` (the exhibited pair is off-diagonal on BOTH
  input and output labels, so the conclusion is not a disguised `pureOf` claim), and
  `embed_still_refuses_H` (the straight-line fragment still refuses what it should).
  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Textbook.Semantic.Composition.WorkBandLinearity
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail

namespace FormalRV.QParamSpec.CorpusShorRow.EmbedOuter

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.QParamSpec.CorpusShorRow.WorkBand
open FormalRV.BQAlgo
open Matrix

set_option autoImplicit false

/-! ## §1  THE STRAIGHT-LINE TRANSPORT, ∀-OFFSET, AT PAIR STRENGTH -/

/-- **THE OFF-DIAGONAL TWIN OF `straightLine_c_eval_pureOf`.**  Same five hypotheses, same
∀-offset, conclusion is `OuterRelabel` instead of a `pureOf → pureOf` equation.

The proof is `straightLine_c_eval_pureOf`'s proof VERBATIM except for two edits:
  * `congrFun hce` is applied at `f_to_vec dim f * (f_to_vec dim f')ᴴ` rather than at `pureOf dim f`;
  * the leaf `c_eval_embedU_pureOf … (uc_eval_toUCom_acts_on_basis …)` becomes
    `MeasuredStageCoherence.embedU_toUCom_outer`, which is literally `c_eval_embedU_pureOf`'s proof
    with `conj_outer_product₂` in place of `conj_outer_product`. -/
theorem straightLine_c_eval_outerRelabel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat)
    (g : Gate) (hg : c.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift off g))
    (C : BaseCom dim) (hC : c.toBaseCom aenv dim env off = some C) :
    OuterRelabel dim C (Gate.applyNat (gateShift off g)) := by
  intro f f'
  obtain ⟨g', hg', hce⟩ := straightLine_collapses dim hd aenv c hfrag env off
  have hgg : g' = g := by
    rw [hg'] at hg; exact Option.some.inj hg
  subst hgg
  rw [hC] at hce
  have hstep := congrFun hce (f_to_vec dim f * (f_to_vec dim f')ᴴ)
  show c_eval C _ = _
  rw [show C = (some C).getD Com.cskip from rfl, hstep]
  exact FormalRV.Shor.MeasuredStageCoherence.embedU_toUCom_outer dim (gateShift off g') hwt f f'

/-- The offset-free form, the twin of `straightLine_c_eval_pureOf_zero`. -/
theorem straightLine_c_eval_outerRelabel_zero (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv)
    (g : Gate) (hg : c.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim g)
    (C : BaseCom dim) (hC : c.toBaseCom aenv dim env 0 = some C) :
    OuterRelabel dim C (Gate.applyNat g) := by
  have h := straightLine_c_eval_outerRelabel dim hd aenv c hfrag env 0 g hg
    (by rw [gateShift_zero]; exact hwt) C hC
  rw [gateShift_zero] at h
  exact h

/-! ## §2  …AND THROUGH AN `.embed` — the (G2-2) shape -/

/-- **THE OFF-DIAGONAL TWIN OF `embed_c_eval_pureOf`.**  ∀-offset.  Proof verbatim: rewrite by the
`embed` arm of the lowering (`embed_toBaseCom`, a `rfl`) and re-apply §1 at the shifted offset. -/
theorem embed_c_eval_outerRelabel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (o : GExpr) (b : Circ)
    (hfrag : straightLine b = true) (env : VarEnv) (off : Nat)
    (g : Gate) (hg : b.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift (off + o.eval env aenv) g))
    (C : BaseCom dim) (hC : (Circ.embed o b).toBaseCom aenv dim env off = some C) :
    OuterRelabel dim C (Gate.applyNat (gateShift (off + o.eval env aenv) g)) := by
  rw [embed_toBaseCom] at hC
  exact straightLine_c_eval_outerRelabel dim hd aenv b hfrag env (off + o.eval env aenv) g hg hwt
    C hC

/-- The caller-facing form: at ambient offset `0` the shift is by the embed offset alone. -/
theorem embed_channel_outerRelabel (dim : Nat) (hd : 0 < dim) (o : GExpr) (b : Circ)
    (hfrag : slFwd b = true) (env : VarEnv)
    (g : Gate) (hg : b.toGate? env [] = some g)
    (hwt : Gate.WellTyped dim (gateShift (o.eval env []) g))
    (C : BaseCom dim) (hC : (Circ.embed o b).toBaseCom [] dim env 0 = some C) :
    OuterRelabel dim C (Gate.applyNat (gateShift (o.eval env []) g)) := by
  have h := embed_c_eval_outerRelabel dim hd [] o b (slFwd_straightLine b hfrag) env 0 g hg
    (by rw [Nat.zero_add]; exact hwt) C hC
  rw [Nat.zero_add] at h
  exact h

/-- ★ A `.embed` NESTED INSIDE A `.embed` — `straightLine` rejects `.embed`, so §2 could not be
applied to its own conclusion; but the lowering's embed arm is an offset shift, so the two offsets
just add.  (This is the shape `modMulMCP` has: an outer `@ shift(m)` around a block that contains
its own `@ shift(bits)`.) -/
theorem embed_embed_c_eval_outerRelabel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv)
    (o₁ o₂ : GExpr) (b : Circ)
    (hfrag : straightLine b = true) (env : VarEnv) (off : Nat)
    (g : Gate) (hg : b.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim
      (gateShift (off + o₁.eval env aenv + o₂.eval env aenv) g))
    (C : BaseCom dim)
    (hC : (Circ.embed o₁ (Circ.embed o₂ b)).toBaseCom aenv dim env off = some C) :
    OuterRelabel dim C (Gate.applyNat (gateShift (off + o₁.eval env aenv + o₂.eval env aenv) g)) := by
  rw [embed_toBaseCom, embed_toBaseCom] at hC
  exact straightLine_c_eval_outerRelabel dim hd aenv b hfrag env
    (off + o₁.eval env aenv + o₂.eval env aenv) g hg hwt C hC

/-! ## §3  THE UPGRADE IS A STRENGTHENING — the old theorems are corollaries -/

/-- `OuterRelabel` specialised at `f' = f` IS the `pureOf` statement. -/
theorem pureOf_of_outerRelabel {dim : Nat} (C : BaseCom dim)
    (g : (Nat → Bool) → (Nat → Bool)) (h : OuterRelabel dim C g) (f : Nat → Bool) :
    c_eval C (pureOf dim f) = pureOf dim (g f) := h f f

/-- ⇒ `straightLine_c_eval_pureOf` is now a one-line corollary of §1 (control that §1 is not
weaker than what it replaces). -/
theorem straightLine_c_eval_pureOf_recovered (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat)
    (g : Gate) (hg : c.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift off g))
    (C : BaseCom dim) (hC : c.toBaseCom aenv dim env off = some C)
    (f : Nat → Bool) :
    c_eval C (pureOf dim f) = pureOf dim (Gate.applyNat (gateShift off g) f) :=
  pureOf_of_outerRelabel C _
    (straightLine_c_eval_outerRelabel dim hd aenv c hfrag env off g hg hwt C hC) f

/-- ⇒ `embed_c_eval_pureOf` likewise. -/
theorem embed_c_eval_pureOf_recovered (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (o : GExpr)
    (b : Circ) (hfrag : straightLine b = true) (env : VarEnv) (off : Nat)
    (g : Gate) (hg : b.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift (off + o.eval env aenv) g))
    (C : BaseCom dim) (hC : (Circ.embed o b).toBaseCom aenv dim env off = some C)
    (f : Nat → Bool) :
    c_eval C (pureOf dim f) = pureOf dim (Gate.applyNat (gateShift (off + o.eval env aenv) g) f) :=
  pureOf_of_outerRelabel C _
    (embed_c_eval_outerRelabel dim hd aenv o b hfrag env off g hg hwt C hC) f

/-! ## §4  IT COMPOSES — which is the whole point of targeting `OuterRelabel`

`outerRelabel_useq` is already proved in `WorkBandLinearity`.  So an embedded straight-line leaf now
plugs into a `Com.useq` chain without redoing anything. -/

/-- Two embedded straight-line blocks, sequenced on the density rail: the composite relabels. -/
theorem embed_seq_outerRelabel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv)
    (o₁ o₂ : GExpr) (b₁ b₂ : Circ)
    (hf₁ : straightLine b₁ = true) (hf₂ : straightLine b₂ = true)
    (env : VarEnv) (off : Nat)
    (g₁ g₂ : Gate) (hg₁ : b₁.toGate? env aenv = some g₁) (hg₂ : b₂.toGate? env aenv = some g₂)
    (hwt₁ : Gate.WellTyped dim (gateShift (off + o₁.eval env aenv) g₁))
    (hwt₂ : Gate.WellTyped dim (gateShift (off + o₂.eval env aenv) g₂))
    (C₁ C₂ : BaseCom dim)
    (hC₁ : (Circ.embed o₁ b₁).toBaseCom aenv dim env off = some C₁)
    (hC₂ : (Circ.embed o₂ b₂).toBaseCom aenv dim env off = some C₂) :
    OuterRelabel dim (Com.useq C₁ C₂)
      (fun f => Gate.applyNat (gateShift (off + o₂.eval env aenv) g₂)
        (Gate.applyNat (gateShift (off + o₁.eval env aenv) g₁) f)) :=
  outerRelabel_useq C₁ C₂ _ _
    (embed_c_eval_outerRelabel dim hd aenv o₁ b₁ hf₁ env off g₁ hg₁ hwt₁ C₁ hC₁)
    (embed_c_eval_outerRelabel dim hd aenv o₂ b₂ hf₂ env off g₂ hg₂ hwt₂ C₂ hC₂)

/-! ## §5  NON-VACUITY

Two obligations.  (a) the hypothesis bundle of §2 is jointly satisfiable at a CONCRETE embed, and
(b) the conclusion really is off-diagonal — i.e. it says something at `f ≠ f'` and the two output
labels are DISTINCT, so §1/§2 are not silently the diagonal statement again. -/

/-- (a) A concrete `.embed`: `@ shift(4) (CX 0 1)` lowers at `dim = 16`, ambient offset `3`, and all
five hypotheses of §2 hold.  So §2 is not vacuous. -/
theorem embed_hypotheses_inhabited :
    straightLine (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) = true
    ∧ (Circ.CX (GExpr.lit 0) (GExpr.lit 1)).toGate? [] [] = some (Gate.CX 0 1)
    ∧ (GExpr.lit 4).eval ([] : VarEnv) ([] : ArrEnv) = 4
    ∧ Gate.WellTyped 16 (gateShift (3 + 4) (Gate.CX 0 1))
    ∧ ∃ C : BaseCom 16,
        (Circ.embed (GExpr.lit 4) (Circ.CX (GExpr.lit 0) (GExpr.lit 1))).toBaseCom [] 16 [] 3
          = some C := by
  refine ⟨rfl, rfl, rfl, ?_, ⟨_, rfl⟩⟩
  show (3 + 4) + 0 < 16 ∧ (3 + 4) + 1 < 16 ∧ (3 + 4) + 0 ≠ (3 + 4) + 1
  exact ⟨by omega, by omega, by omega⟩

/-- …and the transport FIRES on it: the channel of that concrete embedded block relabels every
basis PAIR by `Gate.applyNat (Gate.CX 7 8)`. -/
theorem embed_transport_fires :
    ∃ C : BaseCom 16,
      (Circ.embed (GExpr.lit 4) (Circ.CX (GExpr.lit 0) (GExpr.lit 1))).toBaseCom [] 16 [] 3
          = some C
      ∧ OuterRelabel 16 C (Gate.applyNat (gateShift (3 + 4) (Gate.CX 0 1))) := by
  refine ⟨_, rfl, ?_⟩
  refine embed_c_eval_outerRelabel 16 (by omega) [] (GExpr.lit 4)
    (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) rfl [] 3 (Gate.CX 0 1) rfl ?_ _ rfl
  show (3 + 4) + 0 < 16 ∧ (3 + 4) + 1 < 16 ∧ (3 + 4) + 0 ≠ (3 + 4) + 1
  exact ⟨by omega, by omega, by omega⟩

/-- (b) THE OFF-DIAGONAL CONTROL.  A genuinely off-diagonal pair: `f ≠ f'`, and the two OUTPUT
labels are distinct too.  So the equation §1/§2 supply at this pair is a statement about
`|u⟩⟨v|` with `u ≠ v` — not a disguised `pureOf` claim.

Take `f = 0…0` and `f' = ` "wire 7 set".  Under `CX 7 8` the control wire 7 is never written, so
wire 7 still separates the two OUTPUT labels. -/
theorem outerRelabel_is_genuinely_off_diagonal :
    (fun _ => false) ≠ (update (fun _ => false) 7 true)
    ∧ Gate.applyNat (gateShift (3 + 4) (Gate.CX 0 1)) (fun _ => false)
        ≠ Gate.applyNat (gateShift (3 + 4) (Gate.CX 0 1)) (update (fun _ => false) 7 true) := by
  constructor
  · intro h
    -- both sides at wire 7: `false` vs `true`, by computation.
    have h7 : (false : Bool) = true := congrFun h 7
    exact absurd h7 (by simp)
  · intro h
    -- `gateShift 7 (CX 0 1) = CX 7 8`, and `applyNat` writes only wire 8, so wire 7 is untouched
    -- on both sides: `false` vs `true`.
    have h7 : (false : Bool) = true := congrFun h 7
    exact absurd h7 (by simp)

/-- ⚠ NEGATIVE CONTROL — the fragment hypothesis is load-bearing here exactly as in the `pureOf`
version: `straightLine` refuses the inner block if it contains an `H`, so §2 cannot be quietly
applied to a non-permutation. -/
theorem embed_still_refuses_H :
    straightLine (Circ.H (GExpr.lit 0)) = false
    ∧ straightLine (Circ.embed (GExpr.lit 4) (Circ.X (GExpr.lit 0))) = false := ⟨rfl, rfl⟩

/-! ## §6  ⚠ THE UPGRADE IS NOT FREE — `OuterRelabel` IS STRICTLY STRONGER THAN THE `pureOf` FORM

A control for the standing rule.  Had `OuterRelabel dim C g` followed from
`∀ f, c_eval C (pureOf dim f) = pureOf dim (g f)`, §1–§2 would be restating what they replace.

The full-dephasing channel on wire `q` — `Com.meas q cskip cskip`, a legal `BaseCom` — satisfies the
`pureOf` conclusion with relabel `id` and **violates** `OuterRelabel dim _ id`.  ⇒ the pair-level
conclusion carries strictly more information, so §1/§2 are load-bearing. -/

/-- The channel that measures wire `q` and forgets the result. -/
noncomputable def dephase (dim q : Nat) : BaseCom dim := Com.meas q Com.cskip Com.cskip

/-- Any two basis labels have a NONZERO outer product. -/
theorem outer_ne_zero (dim : Nat) (f f' : Nat → Bool) :
    f_to_vec dim f * (f_to_vec dim f')ᴴ ≠ 0 := by
  intro h
  have h1 : f_to_vec dim f * ((f_to_vec dim f')ᴴ * f_to_vec dim f') = 0 := by
    rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [FormalRV.Shor.ProgramAdapters.CircPairRail.f_to_vec_unit, Matrix.mul_one] at h1
  exact f_to_vec_ne_zero dim f h1

/-- The dephasing channel IS the identity on the diagonal. -/
theorem dephase_pureOf (dim q : Nat) (hq : q < dim) (f : Nat → Bool) :
    c_eval (dephase dim q) (pureOf dim f) = pureOf dim (id f) := by
  show c_eval Com.cskip
        (BaseUCom.proj q dim true * (f_to_vec dim f * (f_to_vec dim f)ᴴ)
          * (BaseUCom.proj q dim true)ᴴ)
      + c_eval Com.cskip
        (BaseUCom.proj q dim false * (f_to_vec dim f * (f_to_vec dim f)ᴴ)
          * (BaseUCom.proj q dim false)ᴴ) = _
  rw [c_eval_skip, c_eval_skip,
      FormalRV.Shor.MeasuredStageCoherence.conj_outer_product₂ (BaseUCom.proj q dim true)
        (f_to_vec dim f) (f_to_vec dim f),
      FormalRV.Shor.MeasuredStageCoherence.conj_outer_product₂ (BaseUCom.proj q dim false)
        (f_to_vec dim f) (f_to_vec dim f),
      proj_true_on_f_to_vec dim q hq f, proj_false_on_f_to_vec dim q hq f]
  by_cases hf : f q
  · rw [if_pos hf, if_pos hf]; simp [pureOf]
  · rw [if_neg hf, if_neg hf]; simp [pureOf]

/-- …and it is NOT an `OuterRelabel`: on the pair `(0…0, 0…0[q:=1])` it outputs `0`, while
`OuterRelabel _ _ id` demands the (nonzero) outer product back. -/
theorem dephase_not_outerRelabel (dim q : Nat) (hq : q < dim) :
    ¬ OuterRelabel dim (dephase dim q) id := by
  intro h
  have hf : (fun _ : Nat => false) q = false := rfl
  have hf' : update (fun _ : Nat => false) q true q = true := by
    simp [update]
  have hval := h (fun _ => false) (update (fun _ => false) q true)
  have hzero : c_eval (dephase dim q)
      (f_to_vec dim (fun _ => false) * (f_to_vec dim (update (fun _ => false) q true))ᴴ) = 0 := by
    show c_eval Com.cskip
          (BaseUCom.proj q dim true
            * (f_to_vec dim (fun _ => false) * (f_to_vec dim (update (fun _ => false) q true))ᴴ)
            * (BaseUCom.proj q dim true)ᴴ)
        + c_eval Com.cskip
          (BaseUCom.proj q dim false
            * (f_to_vec dim (fun _ => false) * (f_to_vec dim (update (fun _ => false) q true))ᴴ)
            * (BaseUCom.proj q dim false)ᴴ) = 0
    rw [c_eval_skip, c_eval_skip,
        FormalRV.Shor.MeasuredStageCoherence.conj_outer_product₂ (BaseUCom.proj q dim true)
          (f_to_vec dim (fun _ => false)) (f_to_vec dim (update (fun _ => false) q true)),
        FormalRV.Shor.MeasuredStageCoherence.conj_outer_product₂ (BaseUCom.proj q dim false)
          (f_to_vec dim (fun _ => false)) (f_to_vec dim (update (fun _ => false) q true)),
        proj_true_on_f_to_vec dim q hq (fun _ => false),
        proj_false_on_f_to_vec dim q hq (update (fun _ => false) q true), hf']
    simp
  rw [hzero] at hval
  exact outer_ne_zero dim (fun _ => false) (update (fun _ => false) q true) hval.symm

/-- ⇒ THE STRICTNESS, PACKAGED: a channel satisfying the `pureOf` form and refuting the pair form.
So promoting `embed_c_eval_pureOf` to `OuterRelabel` genuinely adds content. -/
theorem outerRelabel_strictly_stronger_than_pureOf :
    ∃ (dim : Nat) (C : BaseCom dim),
      (∀ f, c_eval C (pureOf dim f) = pureOf dim (id f)) ∧ ¬ OuterRelabel dim C id :=
  ⟨4, dephase 4 0, dephase_pureOf 4 0 (by omega), dephase_not_outerRelabel 4 0 (by omega)⟩

/-! # §Z ⚠⚠⚠ **REACH — WHAT THIS FILE DOES *NOT* COVER, PROVED**

An adversarial re-check produced these.  They are kept because a transport lemma whose hypothesis
cannot be discharged at the circuit it exists for is the vacuity class this tree keeps paying for,
and the only defence is to state the reach in terms.  `modMulMCP`'s elaboration is spelled out at
`Audit/Textbook/Proof.lean:7733` as
`Circ.seq encodeAdapter (Circ.seq (Circ.embed (lit bits) modMulInPlace) encodeAdapter)`. -/

/-- ⚠ `straightLine` rejects `.embed` through its catch-all, so a `seq` CONTAINING an `embed` is
    never straight-line — at ANY `A B C o`. -/
theorem modMulMCP_shape_is_never_straightLine (A B C : Circ) (o : GExpr) :
    straightLine (Circ.seq A (Circ.seq (Circ.embed o B) C)) = false := by
  show (straightLine A && (straightLine (Circ.embed o B) && straightLine C)) = false
  show (straightLine A && (false && straightLine C)) = false
  simp

/-- ⚠⚠ ⇒ `embed_c_eval_outerRelabel`'s `hfrag` slot at `modMulMCP`'s body is a proof of
    `false = true`.  The lemma is TRUE and UNUSABLE THERE. -/
theorem hfrag_is_false_at_the_modMulMCP_body (A B C : Circ) (o : GExpr) :
    ¬ (straightLine (Circ.seq A (Circ.seq (Circ.embed o B) C)) = true) := by
  rw [modMulMCP_shape_is_never_straightLine A B C o]
  exact Bool.false_ne_true

/-- ⚠ and the NESTED lemma does not match it either — distinct constructors. -/
theorem body_is_a_seq_not_an_embed (A B C : Circ) (o o2 : GExpr) (b : Circ) :
    Circ.seq A (Circ.seq (Circ.embed o B) C) ≠ Circ.embed o2 b := by
  intro h
  exact Circ.noConfusion h

/-- ★ CONTRAST, so the reach limit is attributed to `.embed` and not to a generally narrow
    fragment: `straightLine` DOES accept `seq` and `forRange`. -/
theorem fragment_is_broad_except_for_embed :
    straightLine (Circ.seq (Circ.X (GExpr.lit 0)) (Circ.CX (GExpr.lit 0) (GExpr.lit 1))) = true
    ∧ straightLine (Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 3) (Circ.X (GExpr.var "i"))) = true
    ∧ straightLine (Circ.embed (GExpr.lit 1) (Circ.X (GExpr.lit 0))) = false := ⟨rfl, rfl, rfl⟩

#print axioms modMulMCP_shape_is_never_straightLine
#print axioms hfrag_is_false_at_the_modMulMCP_body
#print axioms body_is_a_seq_not_an_embed
#print axioms fragment_is_broad_except_for_embed

end FormalRV.QParamSpec.CorpusShorRow.EmbedOuter

#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.straightLine_c_eval_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.straightLine_c_eval_outerRelabel_zero
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.embed_c_eval_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.embed_channel_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.embed_embed_c_eval_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.pureOf_of_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.straightLine_c_eval_pureOf_recovered
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.embed_c_eval_pureOf_recovered
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.embed_seq_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.embed_hypotheses_inhabited
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.embed_transport_fires
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.outerRelabel_is_genuinely_off_diagonal
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.embed_still_refuses_H
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.dephase_pureOf
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.dephase_not_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.outer_ne_zero
#print axioms FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.outerRelabel_strictly_stronger_than_pureOf
