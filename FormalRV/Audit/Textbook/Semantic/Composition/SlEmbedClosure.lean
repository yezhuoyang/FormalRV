import FormalRV.Audit.Textbook.Semantic.Composition.EmbedOuterRelabel

/-!
# The straight-line fragment closed under `.embed` (G2-2)

`EmbedOuterRelabel` §Z proves its own reach limit: `straightLine` rejects `.embed`, so the `hfrag` slot of
every transport there is unsatisfiable at `modMulMCP`'s actual body. `ProgramRow` names the repair, a
fragment closed under `.embed`; this module builds it as `slEmbed` (`straightLine` plus the arm
`| .embed _ b => slEmbed b`) and applies it to that body. Its main results are
`slEmbed_c_eval_outerRelabel`, the transport for every offset at pair strength, and
`modMulMCP_outerRelabel`, which upgrades `modMulMCP_channel`'s conclusion from the diagonal `pureOf` form
to the off-diagonal `OuterRelabel` at the same hypotheses, without splitting the body into pieces by
hand.

## Section map

- §1 `slEmbed` and its closure lemmas `slEmbed_seq`, `slEmbed_embed`.
- §2 `slEmbed_of_straightLine`: a genuine extension (and §6 shows the inclusion is strict).
- §3 The three inductions over the wider fragment: `slEmbed_translates`, `slEmbed_lowers`,
  `slEmbed_toBaseCom_c_equiv` / `slEmbed_collapses`.
- §4 `slEmbed_c_eval_outerRelabel` and its `pureOf` corollary.
- §5 `slEmbed_accepts_modMulMCP`, `modMulMCP_outerRelabel`, and the forms at `modMulMCP_channel`'s own
  hypothesis list (`modMulMCP_outerRelabel_at_channel_hypotheses`, `modMulMCP_channel_reproved`,
  `modMulMCP_channel_recovered`).
- §6 Non-vacuity and reach controls (`modMulMCP_transport_fires_concretely`,
  `slEmbed_strictly_extends_straightLine`, `slEmbed_still_refuses`, `embedded_relabel_is_off_diagonal`).

## The `.embed` case

The `.embed` case of §3 is where the two arms meet: `toBaseCom`'s embed arm is an offset shift
(`| .embed o b, env, off => b.toBaseCom aenv dim env (off + o.eval …)`), `toGate?`'s embed arm is
`gateShift (o.eval …)`, and `gateShift_add` (a local copy of `QParam.ExD.gateShift_gateShift`, whose
module is not in this import closure) joins them.
-/

namespace FormalRV.QParamSpec.CorpusShorRow.SlEmbed

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.QParamSpec.CorpusShorRow.WorkBand
open FormalRV.QParamSpec.BasisRail (gate_wellTyped_mono)
open FormalRV.QParamSpec.CorpusShor (shGadgets modMulMCP_toGate encodeAdapter_straightLine
  modMulInPlace_straightLine modMulMCP_channel modmult_inplace_candidate_wellTyped_tight)
open FormalRV.QParam (elabAt)
open FormalRV.Arithmetic
open Matrix

set_option autoImplicit false

/-! ## §1  The fragment, closed under `.embed` -/

/-- **`straightLine` PLUS `.embed`.**  Identical to
`CircBaseComGateFragment.straightLine` except for the one arm `| .embed _ b => slEmbed b`.
Decidable by construction, so a caller discharges it with `rfl`/`decide` on a concrete program. -/
def slEmbed : Circ → Bool
  | .skip               => true
  | .X _                => true
  | .CX _ _             => true
  | .CCX _ _ _          => true
  | .seq a b            => slEmbed a && slEmbed b
  | .ite _ a b          => slEmbed a && slEmbed b
  | .forRange _ _ _ b   => slEmbed b
  | .forRangeH _ _ _ b  => slEmbed b
  | .forRangeDown _ _ b => slEmbed b
  | .embed _ b          => slEmbed b
  | _                   => false

theorem slEmbed_seq (a b : Circ) (ha : slEmbed a = true) (hb : slEmbed b = true) :
    slEmbed (Circ.seq a b) = true := by
  show (slEmbed a && slEmbed b) = true
  rw [ha, hb]; rfl

theorem slEmbed_embed (o : GExpr) (b : Circ) (hb : slEmbed b = true) :
    slEmbed (Circ.embed o b) = true := hb

/-! ## §2  It is an extension -/

/-- **Every `straightLine` circuit is in the new fragment.**  ⇒ nothing that used to transport
stops transporting. -/
theorem slEmbed_of_straightLine : ∀ c : Circ, straightLine c = true → slEmbed c = true := by
  intro c
  induction c with
  | skip => intro _; rfl
  | X _ => intro _; rfl
  | CX _ _ => intro _; rfl
  | CCX _ _ _ => intro _; rfl
  | seq a b iha ihb =>
      intro h
      have h' : straightLine a = true ∧ straightLine b = true := by
        simp only [straightLine, Bool.and_eq_true] at h; exact h
      exact slEmbed_seq a b (iha h'.1) (ihb h'.2)
  | ite _ a b iha ihb =>
      intro h
      have h' : straightLine a = true ∧ straightLine b = true := by
        simp only [straightLine, Bool.and_eq_true] at h; exact h
      show (slEmbed a && slEmbed b) = true
      rw [iha h'.1, ihb h'.2]; rfl
  | forRange _ _ _ b ih =>
      intro h
      have hb : straightLine b = true := by simp only [straightLine] at h; exact h
      exact ih hb
  | forRangeH _ _ _ b ih =>
      intro h
      have hb : straightLine b = true := by simp only [straightLine] at h; exact h
      exact ih hb
  | forRangeDown _ _ b ih =>
      intro h
      have hb : straightLine b = true := by simp only [straightLine] at h; exact h
      exact ih hb
  | H _ => intro h; exact absurd h (by simp [straightLine])
  | Rz _ _ => intro h; exact absurd h (by simp [straightLine])
  | measure _ _ => intro h; exact absurd h (by simp [straightLine])
  | cif _ _ _ => intro h; exact absurd h (by simp [straightLine])
  | cifPar _ _ _ _ _ _ => intro h; exact absurd h (by simp [straightLine])
  | prim _ _ => intro h; exact absurd h (by simp [straightLine])
  | call _ _ => intro h; exact absurd h (by simp [straightLine])
  | ctrl _ _ _ => intro h; exact absurd h (by simp [straightLine])
  | embed _ _ _ => intro h; exact absurd h (by simp [straightLine])

/-! ## §3  The three inductions, re-run

`CircBaseComGateFragment`'s `straightLine_translates` / `straightLine_lowers` /
`toBaseCom_c_equiv_embedU_toGate` are the templates; every case is theirs verbatim, and the ONE new
case is `.embed`, where the two compilers' arms are an offset shift on one side and a `gateShift` on
the other. -/

/-- The `Gate`-side embed arm, INVERTED: from `= some g` on the embed, the body translates. -/
theorem toGate_embed_split (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (b : Circ) (g : Gate)
    (h : (Circ.embed o b).toGate? env aenv = some g) :
    ∃ gb, b.toGate? env aenv = some gb ∧ g = gateShift (o.eval env aenv) gb := by
  have h' : (match b.toGate? env aenv with
             | some x => some (gateShift (o.eval env aenv) x) | none => none) = some g := h
  match hgb : b.toGate? env aenv with
  | some gb => rw [hgb] at h'; exact ⟨gb, rfl, (Option.some.inj h').symm⟩
  | none => rw [hgb] at h'; exact absurd h' (by simp)

/-- A local copy of `QParam.ExD.gateShift_gateShift` — that module is NOT in this import closure,
and this is five lines. -/
theorem gateShift_add (o₁ o₂ : Nat) : ∀ g : Gate, gateShift o₁ (gateShift o₂ g)
    = gateShift (o₁ + o₂) g := by
  intro g
  induction g with
  | I => rfl
  | X q => show Gate.X _ = Gate.X _; rw [Nat.add_assoc]
  | CX a b => show Gate.CX _ _ = Gate.CX _ _; rw [Nat.add_assoc, Nat.add_assoc]
  | CCX a b c =>
      show Gate.CCX _ _ _ = Gate.CCX _ _ _; rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  | seq x y ihx ihy => show Gate.seq _ _ = Gate.seq _ _; rw [ihx, ihy]

/-- **Every `slEmbed` circuit translates to a `Gate`.** -/
theorem slEmbed_translates (aenv : ArrEnv) :
    ∀ (c : Circ), slEmbed c = true → ∀ (env : VarEnv), ∃ g, c.toGate? env aenv = some g := by
  intro c
  induction c with
  | skip => intro _ env; exact ⟨Gate.I, rfl⟩
  | X q => intro _ env; exact ⟨Gate.X (q.eval env aenv), rfl⟩
  | CX a b => intro _ env; exact ⟨Gate.CX (a.eval env aenv) (b.eval env aenv), rfl⟩
  | CCX a b c =>
      intro _ env
      exact ⟨Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv), rfl⟩
  | seq a b iha ihb =>
      intro hfrag env
      have hf : slEmbed a = true ∧ slEmbed b = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this
      obtain ⟨ga, hga⟩ := iha hf.1 env
      obtain ⟨gb, hgb⟩ := ihb hf.2 env
      refine ⟨Gate.seq ga gb, ?_⟩
      show (match a.toGate? env aenv, b.toGate? env aenv with
            | some x, some y => some (Gate.seq x y) | _, _ => none) = _
      rw [hga, hgb]
  | ite p a b iha ihb =>
      intro hfrag env
      have hf : slEmbed a = true ∧ slEmbed b = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this
      show ∃ g, (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv) = some g
      by_cases hp : p.eval env aenv
      · rw [if_pos hp]; exact iha hf.1 env
      · rw [if_neg hp]; exact ihb hf.2 env
  | forRange v lo hi b ih =>
      intro hfrag env
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      show ∃ g, (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => match acc, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv with
          | some g, some h => some (Gate.seq g h) | _, _ => none) (some Gate.I) = some g
      refine foldl_pair_some _ (fun a k => ?_)
        (List.range (hi.eval env aenv - lo.eval env aenv)) Gate.I
      obtain ⟨gk, hgk⟩ := ih hfb ((v, lo.eval env aenv + k) :: env)
      exact ⟨Gate.seq a gk, by rw [hgk]⟩
  | forRangeH v lo hi b ih =>
      intro hfrag env
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hs : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := ih hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      exact ⟨_, toGate_forRangeH_foldr env aenv v lo hi b
        (fun k => (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)⟩
  | forRangeDown v hi b ih =>
      intro hfrag env
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hs : ∀ k, (b.toGate? ((v, k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := ih hfb ((v, k) :: env)
        rw [hgk]; rfl
      exact ⟨_, toGate_forRangeDown_foldl env aenv v hi b
        (fun k => (b.toGate? ((v, k) :: env) aenv).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)⟩
  | embed o b ih =>
      -- THE NEW CASE.  `toGate?`'s own `.embed` arm supplies the `gateShift`.
      intro hfrag env
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      obtain ⟨gb, hgb⟩ := ih hfb env
      refine ⟨gateShift (o.eval env aenv) gb, ?_⟩
      show (match b.toGate? env aenv with
            | some x => some (gateShift (o.eval env aenv) x) | none => none) = _
      rw [hgb]
  | H _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | cifPar _ _ _ _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])

/-- **A `slEmbed` circuit that translates also LOWERS.** -/
theorem slEmbed_lowers (dim : Nat) (aenv : ArrEnv) :
    ∀ (c : Circ), slEmbed c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
      c.toGate? env aenv = some g → (c.toBaseCom aenv dim env off).isSome = true := by
  intro c
  induction c with
  | skip => intro _ _ _ _ _; rfl
  | X _ => intro _ _ _ _ _; rfl
  | CX _ _ => intro _ _ _ _ _; rfl
  | CCX _ _ _ => intro _ _ _ _ _; rfl
  | seq a b iha ihb =>
      intro hfrag env off g hg
      have hf : slEmbed a = true ∧ slEmbed b = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this
      obtain ⟨ga, gb, hga, hgb, _⟩ := toGate_seq_split env aenv a b g hg
      exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq_isSome dim aenv env off a b
        (iha hf.1 env off ga hga) (ihb hf.2 env off gb hgb)
  | ite p a b iha ihb =>
      intro hfrag env off g hg
      have hf : slEmbed a = true ∧ slEmbed b = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this
      have hgi : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv)
          = some g := hg
      have hlow : (Circ.ite p a b).toBaseCom aenv dim env off
          = (if p.eval env aenv then a.toBaseCom aenv dim env off
             else b.toBaseCom aenv dim env off) := rfl
      rw [hlow]
      by_cases hp : p.eval env aenv
      · rw [if_pos hp]; rw [if_pos hp] at hgi; exact iha hf.1 env off g hgi
      · rw [if_neg hp]; rw [if_neg hp] at hgi; exact ihb hf.2 env off g hgi
  | forRange v lo hi b ih =>
      intro hfrag env off _ _
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      refine FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_isSome_of_body dim aenv env off v lo hi b
        (fun k => ?_)
      obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
      exact ih hfb _ off gk hgk
  | forRangeH v lo hi b ih =>
      intro hfrag env off _ _
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        exact ih hfb ((v, lo.eval env aenv + k) :: env) off gk hgk
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeH_foldr dim aenv env off v lo hi b
        (fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | forRangeDown v hi b ih =>
      intro hfrag env off _ _
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, k) :: env)
        exact ih hfb ((v, k) :: env) off gk hgk
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeDown_foldl dim aenv env off v hi b
        (fun k => (b.toBaseCom aenv dim ((v, k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | embed o b ih =>
      -- THE NEW CASE.  `toBaseCom`'s embed arm is `rfl`-equal to the body at a shifted offset,
      -- and the IH is ∀-offset.
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      obtain ⟨gb, hgb, _⟩ := toGate_embed_split env aenv o b g hg
      rw [embed_toBaseCom]
      exact ih hfb env (off + o.eval env aenv) gb hgb
  | H _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | cifPar _ _ _ _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])

/-- **THE COLLAPSE, CLOSED UNDER `.embed`.**  The `.embed`-closed twin of
`toBaseCom_c_equiv_embedU_toGate`. -/
theorem slEmbed_toBaseCom_c_equiv (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) :
    ∀ (c : Circ), slEmbed c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
      c.toGate? env aenv = some g →
      BaseCom.c_equiv ((c.toBaseCom aenv dim env off).getD Com.cskip)
        (Com.embedU (Gate.toUCom dim (gateShift off g))) := by
  intro c
  induction c with
  | skip =>
      intro _ env off g hg
      have hgI : g = Gate.I := by
        have : some Gate.I = some g := hg
        exact (Option.some.inj this).symm
      subst hgI
      exact cskip_c_equiv_embedU_ID 0 hd
  | X q =>
      intro _ env off g hg
      have hgX : g = Gate.X (q.eval env aenv) := (Option.some.inj hg).symm
      subst hgX
      exact BaseCom.c_equiv_refl _
  | CX a b =>
      intro _ env off g hg
      have hgc : g = Gate.CX (a.eval env aenv) (b.eval env aenv) := (Option.some.inj hg).symm
      subst hgc
      exact BaseCom.c_equiv_refl _
  | CCX a b c =>
      intro _ env off g hg
      have hgc : g = Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv) :=
        (Option.some.inj hg).symm
      subst hgc
      exact BaseCom.c_equiv_refl _
  | seq a b iha ihb =>
      intro hfrag env off g hg
      have hfa : slEmbed a = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.1
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.2
      obtain ⟨ga, gb, hga, hgb, hgsplit⟩ := toGate_seq_split env aenv a b g hg
      subst hgsplit
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
        (slEmbed_lowers dim aenv a hfa env off ga hga)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
        (slEmbed_lowers dim aenv b hfb env off gb hgb)
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim aenv env off a b x y hx hy]
      have hax : BaseCom.c_equiv x (Com.embedU (Gate.toUCom dim (gateShift off ga))) := by
        have := iha hfa env off ga hga; rwa [hx] at this
      have hby : BaseCom.c_equiv y (Com.embedU (Gate.toUCom dim (gateShift off gb))) := by
        have := ihb hfb env off gb hgb; rwa [hy] at this
      exact (BaseCom.c_useq_congr _ _ _ _ hax hby).trans
        (BaseCom.c_equiv_useq_embedU_embedU _ _)
  | ite p a b iha ihb =>
      intro hfrag env off g hg
      have hfa : slEmbed a = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.1
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.2
      by_cases hp : p.eval env aenv
      · have hga : a.toGate? env aenv = some g := by
          have : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv) = some g := hg
          rwa [if_pos hp] at this
        have hlow : (Circ.ite p a b).toBaseCom aenv dim env off = a.toBaseCom aenv dim env off := by
          show (if p.eval env aenv then a.toBaseCom aenv dim env off
                else b.toBaseCom aenv dim env off) = _
          rw [if_pos hp]
        rw [hlow]
        exact iha hfa env off g hga
      · have hgb : b.toGate? env aenv = some g := by
          have : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv) = some g := hg
          rwa [if_neg hp] at this
        have hlow : (Circ.ite p a b).toBaseCom aenv dim env off = b.toBaseCom aenv dim env off := by
          show (if p.eval env aenv then a.toBaseCom aenv dim env off
                else b.toBaseCom aenv dim env off) = _
          rw [if_neg hp]
        rw [hlow]
        exact ihb hfb env off g hgb
  | forRange v lo hi b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        exact slEmbed_lowers dim aenv b hfb ((v, lo.eval env aenv + k) :: env) off gk hgk
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC := fun k => (Option.some_get (hsC k)).symm
      have hcell : ∀ k, BaseCom.c_equiv
          ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hsC k))
          (Com.embedU (Gate.toUCom dim (gateShift off
            ((b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k))))) := by
        intro k
        have := ih hfb ((v, lo.eval env aenv + k) :: env) off _ (hbodyG k)
        rwa [hbodyC k] at this
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off v lo hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans (toGate_forRange_foldl env aenv v lo hi b _ hbodyG))
      subst hgg
      exact foldl_collapse_free dim off _ _ hcell _ Com.cskip Gate.I
        (cskip_c_equiv_embedU_ID 0 hd)
  | forRangeH v lo hi b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        exact slEmbed_lowers dim aenv b hfb ((v, lo.eval env aenv + k) :: env) off gk hgk
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC := fun k => (Option.some_get (hsC k)).symm
      have hcell : ∀ k, BaseCom.c_equiv
          ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hsC k))
          (Com.embedU (Gate.toUCom dim (gateShift off
            ((b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k))))) := by
        intro k
        have := ih hfb ((v, lo.eval env aenv + k) :: env) off _ (hbodyG k)
        rwa [hbodyC k] at this
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeH_foldr dim aenv env off v lo hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans
        (toGate_forRangeH_foldr env aenv v lo hi b _ hbodyG))
      subst hgg
      exact foldr_collapse_free dim off _ _ hcell _ Com.cskip Gate.I
        (cskip_c_equiv_embedU_ID 0 hd)
  | forRangeDown v hi b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, k) :: env)
        rw [hgk]; rfl
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, k) :: env)
        exact slEmbed_lowers dim aenv b hfb ((v, k) :: env) off gk hgk
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC := fun k => (Option.some_get (hsC k)).symm
      have hcell : ∀ k, BaseCom.c_equiv
          ((b.toBaseCom aenv dim ((v, k) :: env) off).get (hsC k))
          (Com.embedU (Gate.toUCom dim (gateShift off
            ((b.toGate? ((v, k) :: env) aenv).get (hsG k))))) := by
        intro k
        have := ih hfb ((v, k) :: env) off _ (hbodyG k)
        rwa [hbodyC k] at this
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeDown_foldl dim aenv env off v hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans
        (toGate_forRangeDown_foldl env aenv v hi b _ hbodyG))
      subst hgg
      exact foldl_collapse_free dim off _ _ hcell _ Com.cskip Gate.I
        (cskip_c_equiv_embedU_ID 0 hd)
  | embed o b ih =>
      -- THE NEW CASE — the whole of (G2-2) in five lines.  The density side shifts the
      -- OFFSET (`embed_toBaseCom`); the gate side applies `gateShift`; `gateShift_add` joins them.
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      obtain ⟨gb, hgb, hgeq⟩ := toGate_embed_split env aenv o b g hg
      subst hgeq
      rw [embed_toBaseCom, gateShift_add]
      exact ih hfb env (off + o.eval env aenv) gb hgb
  | H _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | cifPar _ _ _ _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])

/-- The packaged form — the `.embed`-closed twin of `straightLine_collapses`. -/
theorem slEmbed_collapses (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : slEmbed c = true) (env : VarEnv) (off : Nat) :
    ∃ g, c.toGate? env aenv = some g
      ∧ BaseCom.c_equiv ((c.toBaseCom aenv dim env off).getD Com.cskip)
          (Com.embedU (Gate.toUCom dim (gateShift off g))) := by
  obtain ⟨g, hg⟩ := slEmbed_translates aenv c hfrag env
  exact ⟨g, hg, slEmbed_toBaseCom_c_equiv dim hd aenv c hfrag env off g hg⟩

/-! ## §4  The transport, ∀-offset, at pair strength

This is `EmbedOuterRelabel.straightLine_c_eval_outerRelabel` with `slEmbed_collapses` in place of
`straightLine_collapses` — i.e. THE named residual of that file, with the `hfrag` slot now
satisfiable at a `.embed`. -/

/-- **(G2-2).**  For any circuit in the `.embed`-CLOSED fragment: the lowering's channel
relabels every basis PAIR by the `Gate` the same term parses to, shifted by the ambient offset. -/
theorem slEmbed_c_eval_outerRelabel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : slEmbed c = true) (env : VarEnv) (off : Nat)
    (g : Gate) (hg : c.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift off g))
    (C : BaseCom dim) (hC : c.toBaseCom aenv dim env off = some C) :
    OuterRelabel dim C (Gate.applyNat (gateShift off g)) := by
  intro f f'
  obtain ⟨g', hg', hce⟩ := slEmbed_collapses dim hd aenv c hfrag env off
  have hgg : g' = g := by
    rw [hg'] at hg; exact Option.some.inj hg
  subst hgg
  rw [hC] at hce
  have hstep := congrFun hce (f_to_vec dim f * (f_to_vec dim f')ᴴ)
  show c_eval C _ = _
  rw [show C = (some C).getD Com.cskip from rfl, hstep]
  exact FormalRV.Shor.MeasuredStageCoherence.embedU_toUCom_outer dim (gateShift off g') hwt f f'

/-- The offset-free form. -/
theorem slEmbed_c_eval_outerRelabel_zero (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : slEmbed c = true) (env : VarEnv)
    (g : Gate) (hg : c.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim g)
    (C : BaseCom dim) (hC : c.toBaseCom aenv dim env 0 = some C) :
    OuterRelabel dim C (Gate.applyNat g) := by
  have h := slEmbed_c_eval_outerRelabel dim hd aenv c hfrag env 0 g hg
    (by rw [gateShift_zero]; exact hwt) C hC
  rw [gateShift_zero] at h
  exact h

/-- The diagonal form is recovered — nothing is traded away against
`CircTwoRailBridge.straightLine_c_eval_pureOf`, whose fragment is strictly smaller. -/
theorem slEmbed_c_eval_pureOf (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : slEmbed c = true) (env : VarEnv) (off : Nat)
    (g : Gate) (hg : c.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift off g))
    (C : BaseCom dim) (hC : c.toBaseCom aenv dim env off = some C)
    (f : Nat → Bool) :
    c_eval C (FormalRV.QParamSpec.BasisRail.pureOf dim f)
      = FormalRV.QParamSpec.BasisRail.pureOf dim (Gate.applyNat (gateShift off g) f) :=
  slEmbed_c_eval_outerRelabel dim hd aenv c hfrag env off g hg hwt C hC f f

/-! ## §5  The point — it accepts `modMulMCP`'s actual body, and fires there

`Proof.lean:7729-7740` spells out that the elaboration of the `modMulMCP` call at fuel `F+27` IS
`Circ.seq A (Circ.seq (Circ.embed (lit bits) M) A')` with `A`,`A'` the `encodeAdapter`
elaborations and `M` the `modMulInPlace` one.  §Z of `EmbedOuterRelabel.lean` proves
`straightLine` of that is `false`.  `slEmbed` of it is `true`. -/

/-- **THE FRAGMENT ACCEPTS `modMulMCP`'s ELABORATED BODY** — ∀ `bits N a ainv F env`.
Contrast `EmbedOuterRelabel.hfrag_is_false_at_the_modMulMCP_body`. -/
theorem slEmbed_accepts_modMulMCP (bits N a ainv F : Nat) (env1 : VarEnv) :
    slEmbed (elabAt shGadgets [] (F+27) env1
      (Circ.call "modMulMCP" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)) = true := by
  show slEmbed (Circ.seq _ (Circ.seq (Circ.embed (GExpr.lit bits) _) _)) = true
  exact slEmbed_seq _ _
    (slEmbed_of_straightLine _ (encodeAdapter_straightLine bits (F+14) env1))
    (slEmbed_seq _ _
      (slEmbed_embed _ _
        (slEmbed_of_straightLine _ (modMulInPlace_straightLine bits N a ainv F env1)))
      (slEmbed_of_straightLine _ (encodeAdapter_straightLine bits (F+13) env1)))

/-- **THE ROW'S CHANNEL, AT PAIR STRENGTH, IN ONE APPLICATION.**

`modMulMCP_channel` (`Proof.lean:7697`) is the diagonal statement, and it had to be assembled by
hand: split the body with `c_eval_useq_basis`, lower the two adapters as `gateCom`s, and give the
middle to `embed_c_eval_pureOf`.  With the fragment closed under `.embed` the whole body goes
through ONE transport, and the conclusion is the off-diagonal `OuterRelabel`. -/
theorem modMulMCP_outerRelabel (dim bits N a ainv F : Nat) (env venv : VarEnv)
    (hd : 0 < dim)
    (hwt : Gate.WellTyped dim (modmult_MCP_gate bits N a ainv))
    (Cm : BaseCom dim)
    (hC : (elabAt shGadgets [] (F+27) env
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    OuterRelabel dim Cm (Gate.applyNat (modmult_MCP_gate bits N a ainv)) :=
  slEmbed_c_eval_outerRelabel_zero dim hd [] _ (slEmbed_accepts_modMulMCP bits N a ainv F env)
    venv _ (modMulMCP_toGate bits N a ainv F env venv) hwt Cm hC

/-- …and the `WellTyped` side condition is DISCHARGED from the shipped arithmetic bounds, so the
hypothesis bundle is not a place to hide a false green.  `modmult_total_dim bits = 4*bits+11`. -/
theorem modMulMCP_outerRelabel_of_bounds (dim bits N a ainv F : Nat) (env venv : VarEnv)
    (hd : 0 < dim) (hb1 : 1 ≤ bits) (hN0 : 0 < N) (hN : N ≤ 2^bits) (h2N : 2*N ≤ 2^bits)
    (hdim : modmult_total_dim bits ≤ dim)
    (Cm : BaseCom dim)
    (hC : (elabAt shGadgets [] (F+27) env
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    OuterRelabel dim Cm (Gate.applyNat (modmult_MCP_gate bits N a ainv)) :=
  modMulMCP_outerRelabel dim bits N a ainv F env venv hd
    (gate_wellTyped_mono (modmult_MCP_gate_wellTyped bits N a ainv hb1 hN0 hN h2N) hdim) Cm hC

/-! ### …and at `modMulMCP_channel`'s *own* hypothesis list, character for character

`modmult_total_dim bits = 4*bits+11`, but `modMulMCP_channel` runs at the corpus block width
`4*bits+3` and takes `hwtA` as a hypothesis instead.  So the two bundles are NOT the same, and
claiming "same hypotheses" without matching them would be exactly the vacuity move this tree keeps
paying for.  This pair matches them: `modmult_MCP_gate`'s well-typedness at the corpus width is
derivable from `modMulMCP_channel`'s own `hb1`, `hdim` and `hwtA` — the middle factor is
`Gate.shift bits (modmult_inplace_candidate …)`, which is `modMulMCP_channel`'s own `hwtI`. -/

/-- The corpus-width well-typedness, from `modMulMCP_channel`'s own hypotheses. -/
theorem modmult_MCP_gate_wellTyped_at_corpus_width (dim bits N a ainv : Nat)
    (hb1 : 1 ≤ bits) (hdim : 4*bits+3 ≤ dim)
    (hwtA : Gate.WellTyped dim (encode_to_mult_adapter bits)) :
    Gate.WellTyped dim (modmult_MCP_gate bits N a ainv) := by
  refine ⟨hwtA, ?_, hwtA⟩
  show Gate.WellTyped dim (Gate.shift bits (modmult_inplace_candidate bits N a ainv))
  refine gate_wellTyped_mono (dim := bits + (3*bits+3)) ?_ (by omega)
  exact Gate.shift_wellTyped
    (modmult_inplace_candidate_wellTyped_tight bits N a ainv (3*bits+3) hb1 (le_refl _))

/-- **THE UPGRADE AT `modMulMCP_channel`'s EXACT HYPOTHESIS LIST** — same eight hypotheses,
`OuterRelabel` instead of the diagonal `pureOf` equation. -/
theorem modMulMCP_outerRelabel_at_channel_hypotheses (dim bits N a ainv F : Nat)
    (env venv : VarEnv) (hd : 0 < dim) (hb1 : 1 ≤ bits) (_hN0 : 0 < N) (_h2N : 2*N ≤ 2^bits)
    (hdim : 4*bits+3 ≤ dim)
    (hwtA : Gate.WellTyped dim (encode_to_mult_adapter bits))
    (Cm : BaseCom dim)
    (hC : (elabAt shGadgets [] (F+27) env
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    OuterRelabel dim Cm (Gate.applyNat (modmult_MCP_gate bits N a ainv)) :=
  modMulMCP_outerRelabel dim bits N a ainv F env venv hd
    (modmult_MCP_gate_wellTyped_at_corpus_width dim bits N a ainv hb1 hdim hwtA) Cm hC

/-- ⇒ **`modMulMCP_channel` IS THE DIAGONAL OF IT** — the shipped theorem, re-derived at its own
hypotheses in one line.  Nothing is traded away by the upgrade. -/
theorem modMulMCP_channel_reproved (dim bits N a ainv F : Nat)
    (env venv : VarEnv) (hd : 0 < dim) (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hdim : 4*bits+3 ≤ dim)
    (hwtA : Gate.WellTyped dim (encode_to_mult_adapter bits))
    (Cm : BaseCom dim)
    (hC : (elabAt shGadgets [] (F+27) env
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm)
    (f : Nat → Bool) :
    c_eval Cm (FormalRV.QParamSpec.BasisRail.pureOf dim f)
      = FormalRV.QParamSpec.BasisRail.pureOf dim
          (Gate.applyNat (modmult_MCP_gate bits N a ainv) f) :=
  modMulMCP_outerRelabel_at_channel_hypotheses dim bits N a ainv F env venv hd hb1 hN0 h2N hdim
    hwtA Cm hC f f

/-- ⇒ `modMulMCP_channel`'s conclusion is also a ONE-LINE corollary at the WIDER width. -/
theorem modMulMCP_channel_recovered (dim bits N a ainv F : Nat) (env venv : VarEnv)
    (hd : 0 < dim) (hb1 : 1 ≤ bits) (hN0 : 0 < N) (hN : N ≤ 2^bits) (h2N : 2*N ≤ 2^bits)
    (hdim : modmult_total_dim bits ≤ dim)
    (Cm : BaseCom dim)
    (hC : (elabAt shGadgets [] (F+27) env
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm)
    (f : Nat → Bool) :
    c_eval Cm (FormalRV.QParamSpec.BasisRail.pureOf dim f)
      = FormalRV.QParamSpec.BasisRail.pureOf dim
          (Gate.applyNat (modmult_MCP_gate bits N a ainv) f) :=
  modMulMCP_outerRelabel_of_bounds dim bits N a ainv F env venv hd hb1 hN0 hN h2N hdim Cm hC f f

/-! ## §6  Non-vacuity and reach

THE STANDING RULE: an anti-vacuity witness must be about the WHOLE hypothesis, and must be a
CONCRETE object.  §6a is that: a real `toBaseCom` of the real elaboration, at concrete
`bits=1, N=1, a=0, ainv=0`, `dim = modmult_total_dim 1 = 15`, with EVERY hypothesis discharged and
the conclusion produced. -/

/-- (a) **THE WHOLE BUNDLE IS SATISFIED AT A CONCRETE INSTANCE.**  Not `∃ C`, not a `∀ C`: the
command is `toBaseCom`'s own output on the real elaborated `modMulMCP` call. -/
theorem modMulMCP_transport_fires_concretely :
    ∃ Cm : BaseCom 15,
      (elabAt shGadgets [] (0+27) ([] : VarEnv)
        (Circ.call "modMulMCP"
          [GExpr.lit 1, GExpr.lit 1, GExpr.lit 0, GExpr.lit 0]
          MapExpr.idM)).toBaseCom [] 15 [] 0 = some Cm
      ∧ OuterRelabel 15 Cm (Gate.applyNat (modmult_MCP_gate 1 1 0 0)) := by
  obtain ⟨Cm, hCm⟩ := Option.isSome_iff_exists.mp
    (slEmbed_lowers 15 [] _ (slEmbed_accepts_modMulMCP 1 1 0 0 0 []) [] 0 _
      (modMulMCP_toGate 1 1 0 0 0 [] []))
  refine ⟨Cm, hCm, modMulMCP_outerRelabel_of_bounds 15 1 1 0 0 0 [] [] (by omega) (by omega)
    (by omega) (by norm_num) (by norm_num) (by decide) Cm hCm⟩

/-- (b) **THE TWO PREDICATES DISAGREE AT THE REAL ELABORATED TERM.**  This is the single
statement (G2-2) asks for: `EmbedOuterRelabel`'s `hfrag` slot is `false = true` at
`modMulMCP`'s body; the new fragment's is `true`.  ∀ `bits N a ainv F env`, no numerals. -/
theorem modMulMCP_body_separates_the_two_fragments (bits N a ainv F : Nat) (env1 : VarEnv) :
    straightLine (elabAt shGadgets [] (F+27) env1
      (Circ.call "modMulMCP" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)) = false
    ∧ slEmbed (elabAt shGadgets [] (F+27) env1
      (Circ.call "modMulMCP" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)) = true := by
  refine ⟨?_, slEmbed_accepts_modMulMCP bits N a ainv F env1⟩
  show straightLine (Circ.seq _ (Circ.seq (Circ.embed (GExpr.lit bits) _) _)) = false
  exact FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.modMulMCP_shape_is_never_straightLine _ _ _ _

/-- (b') …and the separation is SHAPE-level, not term-level: it holds at every `seq/embed/seq`. -/
theorem slEmbed_strictly_extends_straightLine (A B C : Circ) (o : GExpr)
    (hA : slEmbed A = true) (hB : slEmbed B = true) (hC : slEmbed C = true) :
    straightLine (Circ.seq A (Circ.seq (Circ.embed o B) C)) = false
    ∧ slEmbed (Circ.seq A (Circ.seq (Circ.embed o B) C)) = true := by
  refine ⟨FormalRV.QParamSpec.CorpusShorRow.EmbedOuter.modMulMCP_shape_is_never_straightLine
    A B C o, ?_⟩
  exact slEmbed_seq _ _ hA (slEmbed_seq _ _ (slEmbed_embed _ _ hB) hC)

/-- (c) NEGATIVE CONTROL — the fragment still refuses everything it must.  `.embed` was the ONLY
arm added; `H`, `Rz`, `measure`, `cif`, `prim`, `call` and `ctrl` are still out, so §4 cannot be
quietly applied to a non-permutation or to an unexpanded call. -/
theorem slEmbed_still_refuses :
    slEmbed (Circ.H (GExpr.lit 0)) = false
    ∧ slEmbed (Circ.embed (GExpr.lit 4) (Circ.H (GExpr.lit 0))) = false
    ∧ slEmbed (Circ.Rz (GExpr.lit 0) (GExpr.lit 1)) = false
    ∧ slEmbed (Circ.measure (GExpr.lit 0) (GExpr.lit 0)) = false
    ∧ slEmbed (Circ.ctrl (GExpr.lit 0) (Circ.X (GExpr.lit 1))) = false
    ∧ slEmbed (Circ.call "g" [] MapExpr.idM) = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (d) and the `.embed` arm is really RECURSIVE — nested embeds are accepted, and the offsets
compose, which is what `gateShift_add` says. -/
theorem slEmbed_accepts_nested_embed :
    slEmbed (Circ.embed (GExpr.lit 4) (Circ.embed (GExpr.lit 3) (Circ.X (GExpr.lit 0)))) = true
    ∧ straightLine (Circ.embed (GExpr.lit 4) (Circ.embed (GExpr.lit 3) (Circ.X (GExpr.lit 0))))
        = false := ⟨rfl, rfl⟩

/-- (e) the conclusion of §4 is genuinely OFF-diagonal at an embedded circuit: distinct inputs go
to distinct outputs, so the pair equation is about `|u⟩⟨v|` with `u ≠ v`. -/
theorem embedded_relabel_is_off_diagonal :
    ∃ C : BaseCom 16,
      (Circ.embed (GExpr.lit 4) (Circ.embed (GExpr.lit 3)
        (Circ.CX (GExpr.lit 0) (GExpr.lit 1)))).toBaseCom [] 16 [] 3 = some C
      ∧ OuterRelabel 16 C (Gate.applyNat (gateShift 3 (gateShift 4 (gateShift 3 (Gate.CX 0 1)))))
      ∧ Gate.applyNat (gateShift 3 (gateShift 4 (gateShift 3 (Gate.CX 0 1)))) (fun _ => false)
          ≠ Gate.applyNat (gateShift 3 (gateShift 4 (gateShift 3 (Gate.CX 0 1))))
              (update (fun _ => false) 10 true) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · refine slEmbed_c_eval_outerRelabel 16 (by omega) []
      (Circ.embed (GExpr.lit 4) (Circ.embed (GExpr.lit 3)
        (Circ.CX (GExpr.lit 0) (GExpr.lit 1)))) rfl [] 3
      (gateShift 4 (gateShift 3 (Gate.CX 0 1))) rfl ?_ _ rfl
    show (3 + (4 + (3 + 0))) < 16 ∧ (3 + (4 + (3 + 1))) < 16
      ∧ (3 + (4 + (3 + 0))) ≠ (3 + (4 + (3 + 1)))
    exact ⟨by omega, by omega, by omega⟩
  · intro h
    have h10 : (false : Bool) = true := congrFun h 10
    exact absurd h10 (by simp)

end FormalRV.QParamSpec.CorpusShorRow.SlEmbed

#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_of_straightLine
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.toGate_embed_split
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.gateShift_add
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_translates
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_lowers
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_toBaseCom_c_equiv
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_collapses
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_c_eval_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_c_eval_outerRelabel_zero
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_c_eval_pureOf
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_accepts_modMulMCP
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.modMulMCP_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.modMulMCP_outerRelabel_of_bounds
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.modmult_MCP_gate_wellTyped_at_corpus_width
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.modMulMCP_outerRelabel_at_channel_hypotheses
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.modMulMCP_channel_reproved
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.modMulMCP_channel_recovered
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.modMulMCP_transport_fires_concretely
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.modMulMCP_body_separates_the_two_fragments
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_strictly_extends_straightLine
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_still_refuses
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.slEmbed_accepts_nested_embed
#print axioms FormalRV.QParamSpec.CorpusShorRow.SlEmbed.embedded_relabel_is_off_diagonal
