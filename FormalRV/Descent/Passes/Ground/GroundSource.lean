import FormalRV.Descent.Passes.Regroup
import FormalRV.QParamSpecPPM.ScopedPackets.SourceSequenceAssociation

/-!
# Source execution without fuel bookkeeping, and the regrouping is sound

`SourceExecution.At gs f …` fixes an elaboration fuel.  Siblings proved at different fuels do not
compose, and the fuel-stability certificate `groundAfter` is false for every recursive gadget
(`unaryQROMSegCoh`).  `GAt` is the fuel-free form: the source executes to `C` at every fuel from
some point on.  It composes freely, and sequencing inverts exactly, because `Com.useq` is a
constructor.

`SrcEquiv.sound`: sources equal up to sequence association and `skip` units execute to channels
that are `Related` — equal as channels, with the same fresh wires.  With `dict_regroup`, a
theorem about the regrouped source is a theorem about the source.  `SrcEquiv.sound_of` is the
same for any relation on commands that is an equivalence, a congruence for sequences and record
branches, with sequences associative and `skip` their unit (`SeqCongr`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceExecution (At)
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)
open FormalRV.QParamSpecPPM.Junk (ComFresh)

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- **Eventual source execution**: from some fuel on, the source executes to `C`. -/
def GAt (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (c : Circ)
    (C : BaseCom dim) : Prop :=
  ∃ f, ∀ g, f ≤ g → At gs g ae dim env off c C

theorem GAt.at {env : VarEnv} {off : Nat} {c : Circ} {C : BaseCom dim}
    (h : GAt gs ae dim env off c C) : ∃ f, At gs f ae dim env off c C :=
  let ⟨f, hf⟩ := h
  ⟨f, hf f le_rfl⟩

theorem GAt.of_ge {env : VarEnv} {off : Nat} {c : Circ} {C : BaseCom dim} (f : Nat)
    (h : ∀ g, f ≤ g → At gs g ae dim env off c C) : GAt gs ae dim env off c C := ⟨f, h⟩

theorem At.unique {f : Nat} {env : VarEnv} {off : Nat} {c : Circ} {C C' : BaseCom dim}
    (h : At gs f ae dim env off c C) (h' : At gs f ae dim env off c C') : C = C' :=
  Option.some.inj ((h env).symm.trans (h' env))

theorem GAt.unique {env : VarEnv} {off : Nat} {c : Circ} {C C' : BaseCom dim}
    (h : GAt gs ae dim env off c C) (h' : GAt gs ae dim env off c C') : C = C' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  exact At.unique (hf (max f f') (le_max_left _ _)) (hf' (max f f') (le_max_right _ _))

/-! ## Constructors -/

theorem GAt.seq {env : VarEnv} {off : Nat} {a b : Circ} {A B : BaseCom dim}
    (ha : GAt gs ae dim env off a A) (hb : GAt gs ae dim env off b B) :
    GAt gs ae dim env off (.seq a b) (Com.useq A B) := by
  obtain ⟨fa, ha⟩ := ha
  obtain ⟨fb, hb⟩ := hb
  refine ⟨max fa fb + 1, fun g hg ↦ ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  exact (ha g (by omega)).seq (hb g (by omega))

theorem GAt.skip (env : VarEnv) (off : Nat) : GAt gs ae dim env off .skip Com.cskip := by
  refine ⟨0, fun g _ ↦ ?_⟩
  cases g with
  | zero => intro _; rfl
  | succ g => exact FormalRV.QParamSpecPPM.SourceExecution.At.skip gs g ae dim env off

/-! ## Inversions -/

theorem GAt.seq_inv {env : VarEnv} {off : Nat} {a b : Circ} {C : BaseCom dim}
    (h : GAt gs ae dim env off (.seq a b) C) :
    ∃ A B, GAt gs ae dim env off a A ∧ GAt gs ae dim env off b B ∧ C = Com.useq A B := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨A, B, ha, hb, rfl⟩ :=
    FormalRV.QParamSpecPPM.SourceSequenceAssociation.seq_inv (hf (f + 1) (by omega))
  refine ⟨A, B, ⟨f, fun g hg ↦ ?_⟩, ⟨f, fun g hg ↦ ?_⟩, rfl⟩
  · obtain ⟨A', B', ha', _, he⟩ :=
      FormalRV.QParamSpecPPM.SourceSequenceAssociation.seq_inv (hf (g + 1) (by omega))
    cases he
    exact ha'
  · obtain ⟨A', B', _, hb', he⟩ :=
      FormalRV.QParamSpecPPM.SourceSequenceAssociation.seq_inv (hf (g + 1) (by omega))
    cases he
    exact hb'

theorem GAt.skip_inv {env : VarEnv} {off : Nat} {C : BaseCom dim}
    (h : GAt gs ae dim env off .skip C) : C = Com.cskip :=
  GAt.unique h (GAt.skip env off)

theorem At.embed_iff {f : Nat} {env : VarEnv} {off : Nat} {o : GExpr} {b : Circ}
    {C : BaseCom dim} :
    At gs (f + 1) ae dim env off (.embed o b) C ↔
      At gs f ae dim env (off + o.eval env ae) b C := by
  unfold At
  simp only [elab_embed, Circ.toBaseCom, nexpr_eval]

theorem GAt.embed_iff {env : VarEnv} {off : Nat} {o : GExpr} {b : Circ} {C : BaseCom dim} :
    GAt gs ae dim env off (.embed o b) C ↔ GAt gs ae dim env (off + o.eval env ae) b C := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun g hg ↦ At.embed_iff.mp (hf (g + 1) (by omega))⟩
  · rintro ⟨f, hf⟩
    refine ⟨f + 1, fun g hg ↦ ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact At.embed_iff.mpr (hf g (by omega))

theorem At.ite_iff {f : Nat} {env : VarEnv} {off : Nat} {p : GPred} {a b : Circ}
    {C : BaseCom dim} :
    At gs (f + 1) ae dim env off (.ite p a b) C ↔
      At gs f ae dim env off (if p.eval env ae then a else b) C := by
  unfold At
  rw [elab_ite]
  cases p.eval env ae <;> rfl

theorem GAt.ite_iff {env : VarEnv} {off : Nat} {p : GPred} {a b : Circ} {C : BaseCom dim} :
    GAt gs ae dim env off (.ite p a b) C ↔
      GAt gs ae dim env off (if p.eval env ae then a else b) C := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun g hg ↦ At.ite_iff.mp (hf (g + 1) (by omega))⟩
  · rintro ⟨f, hf⟩
    refine ⟨f + 1, fun g hg ↦ ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact At.ite_iff.mpr (hf g (by omega))

theorem At.cif_iff {f : Nat} {env : VarEnv} {off : Nat} {k : GExpr} {b : Circ}
    {C : BaseCom dim} :
    At gs (f + 1) ae dim env off (.cif k b) C ↔
      ∃ B, At gs f ae dim env off b B ∧ C = Com.meas (k.eval env ae) B Com.cskip := by
  unfold At
  simp only [elab_cif, Circ.toBaseCom, nexpr_eval]
  constructor
  · intro h
    have h0 := h env
    split at h0
    · rename_i B hB
      refine ⟨B, fun r ↦ ?_, (Option.some.inj h0).symm⟩
      have hr := h r
      split at hr
      · rename_i B' hB'
        have e := (Option.some.inj hr).trans (Option.some.inj h0).symm
        injection e with _ e2 _
        rw [hB', e2]
      · simp at hr
    · simp at h0
  · rintro ⟨B, hB, rfl⟩ r
    rw [hB r]

theorem GAt.cif_iff {env : VarEnv} {off : Nat} {k : GExpr} {b : Circ} {C : BaseCom dim} :
    GAt gs ae dim env off (.cif k b) C ↔
      ∃ B, GAt gs ae dim env off b B ∧ C = Com.meas (k.eval env ae) B Com.cskip := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨B, _, rfl⟩ := At.cif_iff.mp (hf (f + 1) (by omega))
    refine ⟨B, ⟨f, fun g hg ↦ ?_⟩, rfl⟩
    obtain ⟨B', hB', he⟩ := At.cif_iff.mp (hf (g + 1) (by omega))
    injection he with _ e2 _
    rw [e2]
    exact hB'
  · rintro ⟨B, ⟨f, hf⟩, rfl⟩
    refine ⟨f + 1, fun g hg ↦ ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact At.cif_iff.mpr ⟨B, hf g (by omega), rfl⟩

/-- A lowered ascending unrolling is the fold of its lowered cells. -/
theorem toBaseCom_foldl_seq (r : VarEnv) (off : Nat) (g : Nat → Circ) :
    ∀ (ks : List Nat) (a : Circ),
      (ks.foldl (fun acc k ↦ Circ.seq acc (g k)) a).toBaseCom ae dim r off
        = ks.foldl (fun acc k ↦ match acc, (g k).toBaseCom ae dim r off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) (a.toBaseCom ae dim r off)
  | [], _ => rfl
  | k :: ks, a => by
      rw [List.foldl_cons, List.foldl_cons, toBaseCom_foldl_seq r off g ks]
      rfl

private theorem foldl_congr_mem {α β : Type _} (f g : α → β → α) :
    ∀ (l : List β) (a : α), (∀ a, ∀ b ∈ l, f a b = g a b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
      rw [List.foldl_cons, List.foldl_cons, h a b (by simp)]
      exact foldl_congr_mem f g l _ (fun a' b' hb' ↦ h a' b' (by simp [hb']))

/-- A parity leaf that does not read the binder: binding it changes no elaboration. -/
theorem parLeaf_elab_cons (v : String) (j : Nat) :
    ∀ (f : Nat) (env : VarEnv) (b : Circ), parKeeps v b = true →
      elabAt gs ae f ((v, j) :: env) b = elabAt gs ae f env b := by
  intro f env b h
  have hpb : Circ.parBody b = true := by simp only [parKeeps, Bool.and_eq_true] at h; exact h.1
  have hv : v ∉ Circ.freeVars [] b := by
    simp only [parKeeps, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact h.2
  cases f with
  | zero => rfl
  | succ f =>
      match b, hpb with
      | .X q, _ =>
          simp only [Circ.freeVars] at hv
          simp only [elabAt, Circ.instantiate, EmbedMap.eval_cons_notFree q v j env ae hv]
      | .CX a c, _ =>
          simp only [Circ.freeVars, List.mem_append, not_or] at hv
          simp only [elabAt, Circ.instantiate, EmbedMap.eval_cons_notFree a v j env ae hv.1,
            EmbedMap.eval_cons_notFree c v j env ae hv.2]
      | .Rz a c, _ =>
          simp only [Circ.freeVars, List.mem_append, not_or] at hv
          simp only [elabAt, Circ.instantiate, EmbedMap.eval_cons_notFree a v j env ae hv.1,
            EmbedMap.eval_cons_notFree c v j env ae hv.2]
      | .ctrl a (.Rz t c), _ =>
          simp only [Circ.freeVars, List.mem_append, not_or] at hv
          cases f with
          | zero => simp only [elabAt, Circ.instantiate,
            EmbedMap.eval_cons_notFree a v j env ae hv.1]
          | succ f =>
              simp only [elabAt, Circ.instantiate, EmbedMap.eval_cons_notFree a v j env ae hv.1,
                EmbedMap.eval_cons_notFree t v j env ae hv.2.1,
                EmbedMap.eval_cons_notFree c v j env ae hv.2.2]

/-- A parity leaf that does not read the binder: binding it changes no lowering. -/
theorem parLeaf_toBaseCom_cons (r : VarEnv) (off : Nat) (v : String) (j : Nat) :
    ∀ (b : Circ), parKeeps v b = true →
      b.toBaseCom ae dim ((v, j) :: r) off = b.toBaseCom ae dim r off := by
  intro b h
  have hpb : Circ.parBody b = true := by simp only [parKeeps, Bool.and_eq_true] at h; exact h.1
  have hv : v ∉ Circ.freeVars [] b := by
    simp only [parKeeps, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact h.2
  match b, hpb with
  | .X q, _ =>
      simp only [Circ.freeVars] at hv
      simp only [Circ.toBaseCom, EmbedMap.eval_cons_notFree q v j r ae hv]
  | .CX a c, _ =>
      simp only [Circ.freeVars, List.mem_append, not_or] at hv
      simp only [Circ.toBaseCom, EmbedMap.eval_cons_notFree a v j r ae hv.1,
        EmbedMap.eval_cons_notFree c v j r ae hv.2]
  | .Rz a c, _ =>
      simp only [Circ.freeVars, List.mem_append, not_or] at hv
      simp only [Circ.toBaseCom, EmbedMap.eval_cons_notFree a v j r ae hv.1,
        EmbedMap.eval_cons_notFree c v j r ae hv.2]
  | .ctrl a (.Rz t c), _ =>
      simp only [Circ.freeVars, List.mem_append, not_or] at hv
      simp only [Circ.toBaseCom, EmbedMap.eval_cons_notFree a v j r ae hv.1,
        EmbedMap.eval_cons_notFree t v j r ae hv.2.1, EmbedMap.eval_cons_notFree c v j r ae hv.2.2]

/-- **A record parity lowers as its per-record loop does** — at every reader environment, two
fuel units later (the loop and its compile-time branch each take one).  When elaboration keeps the
parity as one node (`parKeeps`), its tables read back the loop's per-record values and its body —
a parity leaf that does not read the binder — is the loop's body; otherwise the two elaborations
are the same circuit. -/
theorem toBaseCom_elab_cifPar_unfold (f : Nat) (env r : VarEnv) (off : Nat) (v : String)
    (n k : GExpr) (q : GPred) (b : Circ) :
    (elabAt gs ae (f + 3) env (.forRange v (.lit 0) n (.ite q (.cif k b) .skip))).toBaseCom
        ae dim r off
      = (elabAt gs ae (f + 1) env (.cifPar v n k q b)).toBaseCom ae dim r off := by
  have hloop : elabAt gs ae (f + 3) env (.forRange v (.lit 0) n (.ite q (.cif k b) .skip))
      = unrollAsc (fun j ↦ if q.eval ((v, j) :: env) ae
          then .cif (.lit (k.eval ((v, j) :: env) ae)) (elabAt gs ae f ((v, j) :: env) b)
          else .skip) (n.eval env ae) := by
    rw [elab_forRange]
    have h0 : (GExpr.lit 0).eval env ae = 0 := rfl
    rw [h0, Nat.sub_zero]
    congr 1
    funext j
    rw [Nat.zero_add, elab_ite]
    cases (q.eval ((v, j) :: env) ae) <;> rfl
  rw [hloop]
  cases hk : parKeeps v b
  · rw [elab_cifPar_unroll (h := hk)]
  · rw [elab_cifPar_keep (h := hk)]
    have hk' := parKeeps_elab gs ae v f env b hk
    have hpb : Circ.parBody (elabAt gs ae f env b) = true := by
      simp only [parKeeps, Bool.and_eq_true] at hk'; exact hk'.1
    show _ = (match Circ.parBody (elabAt gs ae f env b) with | false => none | true => _)
    rw [hpb]
    simp only [unrollAsc]
    rw [toBaseCom_foldl_seq]
    refine foldl_congr_mem _ _ _ _ (fun acc j hj ↦ ?_)
    have hj' := List.mem_range.mp hj
    have hB : (elabAt gs ae f env b).toBaseCom ae dim ((v, j) :: r) off
        = (elabAt gs ae f ((v, j) :: env) b).toBaseCom ae dim r off := by
      rw [parLeaf_toBaseCom_cons r off v j _ hk', parLeaf_elab_cons v j f env b hk]
    simp only [parTable_read v _ hj', parSel_read v _ hj', hB]
    cases q.eval ((v, j) :: env) ae <;> rfl

/-- **Fuel-free, a record parity executes exactly as its per-record loop.** -/
theorem GAt.cifPar_unfold {env : VarEnv} {off : Nat} {v : String} {n k : GExpr} {q : GPred}
    {b : Circ} {C : BaseCom dim} :
    GAt gs ae dim env off (.cifPar v n k q b) C ↔
      GAt gs ae dim env off (.forRange v (.lit 0) n (.ite q (.cif k b) .skip)) C := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f + 3, fun g hg ↦ ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    intro r
    rw [toBaseCom_elab_cifPar_unfold]
    exact hf (g + 1) (by omega) r
  · rintro ⟨f, hf⟩
    refine ⟨f + 1, fun g hg ↦ ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    intro r
    rw [← toBaseCom_elab_cifPar_unfold]
    exact hf (g + 3) (by omega) r

/-! ## Loops -/

/-- Canonical reading of a cell. -/
noncomputable def cellCom (dim : Nat) (ae : ArrEnv) (r : VarEnv) (off : Nat) (c : Circ) :
    BaseCom dim := (c.toBaseCom ae dim r off).getD Com.cskip

theorem toBaseCom_foldl_inv (r : VarEnv) (off : Nat) (g : Nat → Circ) :
    ∀ (ks : List Nat) (seed : Circ) (C : BaseCom dim),
      (ks.foldl (fun acc k ↦ Circ.seq acc (g k)) seed).toBaseCom ae dim r off = some C →
      ∃ S, seed.toBaseCom ae dim r off = some S ∧
        (∀ k ∈ ks, (g k).toBaseCom ae dim r off = some (cellCom dim ae r off (g k))) ∧
        C = ks.foldl (fun acc k ↦ Com.useq acc (cellCom dim ae r off (g k))) S
  | [], seed, C, h => ⟨C, h, by simp, rfl⟩
  | k :: ks, seed, C, h => by
      obtain ⟨S', hS', hks, rfl⟩ := toBaseCom_foldl_inv r off g ks _ C h
      simp only [Circ.toBaseCom] at hS'
      split at hS'
      · rename_i S X hS hX
        simp only [Option.some.injEq] at hS'
        subst hS'
        have hc : cellCom dim ae r off (g k) = X := by simp [cellCom, hX]
        refine ⟨S, hS, ?_, by simp [List.foldl_cons, hc]⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [hX, hc]
        · exact hks j hj
      · simp at hS'

theorem toBaseCom_foldr_inv (r : VarEnv) (off : Nat) (g : Nat → Circ) :
    ∀ (ks : List Nat) (C : BaseCom dim),
      (ks.foldr (fun k acc ↦ Circ.seq (g k) acc) .skip).toBaseCom ae dim r off = some C →
        (∀ k ∈ ks, (g k).toBaseCom ae dim r off = some (cellCom dim ae r off (g k))) ∧
        C = ks.foldr (fun k acc ↦ Com.useq (cellCom dim ae r off (g k)) acc) Com.cskip
  | [], C, h => by simp only [List.foldr_nil, Circ.toBaseCom, Option.some.injEq] at h; simp [h]
  | k :: ks, C, h => by
      simp only [List.foldr_cons, Circ.toBaseCom] at h
      split at h
      · rename_i X T hX hT
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hks, hT'⟩ := toBaseCom_foldr_inv r off g ks T hT
        have hc : cellCom dim ae r off (g k) = X := by simp [cellCom, hX]
        refine ⟨?_, by simp [List.foldr_cons, hc, hT']⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [hX, hc]
        · exact hks j hj
      · simp at h

theorem foldl_useq_inj : ∀ (ks : List Nat) (X Y : Nat → BaseCom dim) (S S' : BaseCom dim),
    ks.foldl (fun acc k ↦ Com.useq acc (X k)) S = ks.foldl (fun acc k ↦ Com.useq acc (Y k)) S' →
      S = S' ∧ ∀ k ∈ ks, X k = Y k
  | [], _, _, _, _, h => ⟨h, by simp⟩
  | k :: ks, X, Y, S, S', h => by
      obtain ⟨h1, h2⟩ := foldl_useq_inj ks X Y _ _ h
      injection h1 with hS hk
      refine ⟨hS, fun j hj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hk
      · exact h2 j hj

theorem foldr_useq_inj : ∀ (ks : List Nat) (X Y : Nat → BaseCom dim),
    ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip =
        ks.foldr (fun k acc ↦ Com.useq (Y k) acc) Com.cskip →
      ∀ k ∈ ks, X k = Y k
  | [], _, _, _ => by simp
  | k :: ks, X, Y, h => by
      simp only [List.foldr_cons] at h
      injection h with hk h2
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hk
      · exact foldr_useq_inj ks X Y h2 j hj

/-- Finitely many eventual facts hold together. -/
theorem eventually_all {P : Nat → Nat → Prop} (hmono : ∀ k f g, P k f → f ≤ g → P k g) :
    ∀ n, (∀ k < n, ∃ f, P k f) → ∃ F, ∀ k < n, P k F
  | 0, _ => ⟨0, by simp⟩
  | n + 1, h => by
      obtain ⟨F, hF⟩ := eventually_all hmono n (fun k hk ↦ h k (by omega))
      obtain ⟨f, hf⟩ := h n (by omega)
      refine ⟨max F f, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hmono k F _ (hF k hk) (le_max_left _ _)
      · exact hmono k f _ hf (le_max_right _ _)

/-- A fold over cells executes iff each cell does; the cells' channels are determined. -/
theorem At.foldl_iff {env : VarEnv} {off : Nat} (g : Nat → Circ) (ks : List Nat)
    {C : BaseCom dim} :
    (∀ r, (ks.foldl (fun acc k ↦ Circ.seq acc (g k)) .skip).toBaseCom ae dim r off = some C) ↔
      ∃ X : Nat → BaseCom dim, (∀ k ∈ ks, ∀ r, (g k).toBaseCom ae dim r off = some (X k)) ∧
        C = ks.foldl (fun acc k ↦ Com.useq acc (X k)) Com.cskip := by
  constructor
  · intro h
    obtain ⟨S, hS, hks, hC⟩ := toBaseCom_foldl_inv env off g ks .skip C (h env)
    simp only [Circ.toBaseCom, Option.some.injEq] at hS
    subst hS
    refine ⟨fun k ↦ cellCom dim ae env off (g k), fun k hk r ↦ ?_, hC⟩
    obtain ⟨S', hS', hks', hC'⟩ := toBaseCom_foldl_inv r off g ks .skip C (h r)
    simp only [Circ.toBaseCom, Option.some.injEq] at hS'
    subst hS'
    have := (foldl_useq_inj ks _ _ _ _ (hC.symm.trans hC')).2 k hk
    rw [hks' k hk, ← this]
  · rintro ⟨X, hX, rfl⟩ r
    exact FormalRV.QParamSpecPPM.SourceExecution.lower_foldl ae dim r off ks g X (fun k hk ↦ hX k hk r) .skip
      Com.cskip rfl

theorem At.foldr_iff {env : VarEnv} {off : Nat} (g : Nat → Circ) (ks : List Nat)
    {C : BaseCom dim} :
    (∀ r, (ks.foldr (fun k acc ↦ Circ.seq (g k) acc) .skip).toBaseCom ae dim r off = some C) ↔
      ∃ X : Nat → BaseCom dim, (∀ k ∈ ks, ∀ r, (g k).toBaseCom ae dim r off = some (X k)) ∧
        C = ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip := by
  constructor
  · intro h
    obtain ⟨hks, hC⟩ := toBaseCom_foldr_inv env off g ks C (h env)
    refine ⟨fun k ↦ cellCom dim ae env off (g k), fun k hk r ↦ ?_, hC⟩
    obtain ⟨hks', hC'⟩ := toBaseCom_foldr_inv r off g ks C (h r)
    have := foldr_useq_inj ks _ _ (hC.symm.trans hC') k hk
    rw [hks' k hk, ← this]
  · rintro ⟨X, hX, rfl⟩ r
    exact FormalRV.QParamSpecPPM.SourceExecution.lower_foldr ae dim r off ks g X (fun k hk ↦ hX k hk r)

section Loops

variable {env : VarEnv} {off : Nat} {v : String} {b : Circ} {C : BaseCom dim}

/-- The ascending loop, fuel-free: each trip executes, at its own binder value. -/
theorem GAt.forRange_iff {lo hi : GExpr} :
    GAt gs ae dim env off (.forRange v lo hi b) C ↔
      ∃ X : Nat → BaseCom dim,
        (∀ k < hi.eval env ae - lo.eval env ae,
          GAt gs ae dim ((v, lo.eval env ae + k) :: env) off b (X k)) ∧
        C = (List.range (hi.eval env ae - lo.eval env ae)).foldl
          (fun acc k ↦ Com.useq acc (X k)) Com.cskip := by
  have key : ∀ f, At gs (f + 1) ae dim env off (.forRange v lo hi b) C ↔
      ∃ X : Nat → BaseCom dim, (∀ k ∈ List.range (hi.eval env ae - lo.eval env ae),
          At gs f ae dim ((v, lo.eval env ae + k) :: env) off b (X k)) ∧
        C = (List.range (hi.eval env ae - lo.eval env ae)).foldl
          (fun acc k ↦ Com.useq acc (X k)) Com.cskip := by
    intro f
    unfold At
    rw [elab_forRange]
    exact At.foldl_iff (env := env) _ _
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨X, hX, hC⟩ := (key f).mp (hf (f + 1) (by omega))
    refine ⟨X, fun k hk ↦ ⟨f, fun g hg ↦ ?_⟩, hC⟩
    obtain ⟨X', hX', hC'⟩ := (key g).mp (hf (g + 1) (by omega))
    have := (foldl_useq_inj _ _ _ _ _ (hC.symm.trans hC')).2 k (List.mem_range.mpr hk)
    rw [this]
    exact hX' k (List.mem_range.mpr hk)
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨F, hF⟩ := eventually_all
      (P := fun k f ↦ ∀ g, f ≤ g → At gs g ae dim ((v, lo.eval env ae + k) :: env) off b (X k))
      (fun k f g hf hfg g' hg' ↦ hf g' (le_trans hfg hg')) _ (fun k hk ↦ hX k hk)
    refine ⟨F + 1, fun g hg ↦ ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact (key g).mpr ⟨X, fun k hk ↦ hF k (List.mem_range.mp hk) g (by omega), rfl⟩

/-- The head-first loop, fuel-free. -/
theorem GAt.forRangeH_iff {lo hi : GExpr} :
    GAt gs ae dim env off (.forRangeH v lo hi b) C ↔
      ∃ X : Nat → BaseCom dim,
        (∀ k < hi.eval env ae - lo.eval env ae,
          GAt gs ae dim ((v, lo.eval env ae + k) :: env) off b (X k)) ∧
        C = (List.range (hi.eval env ae - lo.eval env ae)).foldr
          (fun k acc ↦ Com.useq (X k) acc) Com.cskip := by
  have key : ∀ f, At gs (f + 1) ae dim env off (.forRangeH v lo hi b) C ↔
      ∃ X : Nat → BaseCom dim, (∀ k ∈ List.range (hi.eval env ae - lo.eval env ae),
          At gs f ae dim ((v, lo.eval env ae + k) :: env) off b (X k)) ∧
        C = (List.range (hi.eval env ae - lo.eval env ae)).foldr
          (fun k acc ↦ Com.useq (X k) acc) Com.cskip := by
    intro f
    unfold At
    rw [elab_forRangeH]
    exact At.foldr_iff (env := env) _ _
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨X, hX, hC⟩ := (key f).mp (hf (f + 1) (by omega))
    refine ⟨X, fun k hk ↦ ⟨f, fun g hg ↦ ?_⟩, hC⟩
    obtain ⟨X', hX', hC'⟩ := (key g).mp (hf (g + 1) (by omega))
    have := foldr_useq_inj _ _ _ (hC.symm.trans hC') k (List.mem_range.mpr hk)
    rw [this]
    exact hX' k (List.mem_range.mpr hk)
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨F, hF⟩ := eventually_all
      (P := fun k f ↦ ∀ g, f ≤ g → At gs g ae dim ((v, lo.eval env ae + k) :: env) off b (X k))
      (fun k f g hf hfg g' hg' ↦ hf g' (le_trans hfg hg')) _ (fun k hk ↦ hX k hk)
    refine ⟨F + 1, fun g hg ↦ ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact (key g).mpr ⟨X, fun k hk ↦ hF k (List.mem_range.mp hk) g (by omega), rfl⟩

/-- The descending loop, fuel-free. -/
theorem GAt.forRangeDown_iff {hi : GExpr} :
    GAt gs ae dim env off (.forRangeDown v hi b) C ↔
      ∃ X : Nat → BaseCom dim,
        (∀ k < hi.eval env ae, GAt gs ae dim ((v, k) :: env) off b (X k)) ∧
        C = (List.range (hi.eval env ae)).reverse.foldl
          (fun acc k ↦ Com.useq acc (X k)) Com.cskip := by
  have key : ∀ f, At gs (f + 1) ae dim env off (.forRangeDown v hi b) C ↔
      ∃ X : Nat → BaseCom dim, (∀ k ∈ (List.range (hi.eval env ae)).reverse,
          At gs f ae dim ((v, k) :: env) off b (X k)) ∧
        C = (List.range (hi.eval env ae)).reverse.foldl
          (fun acc k ↦ Com.useq acc (X k)) Com.cskip := by
    intro f
    unfold At
    rw [elab_forRangeDown]
    exact At.foldl_iff (env := env) _ _
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨X, hX, hC⟩ := (key f).mp (hf (f + 1) (by omega))
    refine ⟨X, fun k hk ↦ ⟨f, fun g hg ↦ ?_⟩, hC⟩
    obtain ⟨X', hX', hC'⟩ := (key g).mp (hf (g + 1) (by omega))
    have hm : k ∈ (List.range (hi.eval env ae)).reverse := by simpa using hk
    have := (foldl_useq_inj _ _ _ _ _ (hC.symm.trans hC')).2 k hm
    rw [this]
    exact hX' k hm
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨F, hF⟩ := eventually_all
      (P := fun k f ↦ ∀ g, f ≤ g → At gs g ae dim ((v, k) :: env) off b (X k))
      (fun k f g hf hfg g' hg' ↦ hf g' (le_trans hfg hg')) _ (fun k hk ↦ hX k hk)
    refine ⟨F + 1, fun g hg ↦ ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact (key g).mpr ⟨X, fun k hk ↦ hF k (by simpa using hk) g (by omega), rfl⟩

end Loops

/-! ## `Related` congruences -/

section Rel

variable {A A' B B' Cc : BaseCom dim}

theorem rel_symm (h : Related A B) : Related B A :=
  ⟨fun ρ ↦ (h.1 ρ).symm, fun w ↦ (h.2 w).symm⟩

theorem rel_trans (h : Related A B) (h' : Related B Cc) : Related A Cc :=
  ⟨fun ρ ↦ (h.1 ρ).trans (h'.1 ρ), fun w ↦ (h.2 w).trans (h'.2 w)⟩

theorem rel_seq (ha : Related A A') (hb : Related B B') :
    Related (Com.useq A B) (Com.useq A' B') :=
  FormalRV.QParamSpecPPM.SourceSequenceAssociation.Related.seq ha hb

theorem rel_assoc (A B Cc : BaseCom dim) :
    Related (Com.useq (Com.useq A B) Cc) (Com.useq A (Com.useq B Cc)) :=
  ⟨fun _ ↦ rfl, fun _ ↦ by simp only [ComFresh, and_assoc]⟩

theorem rel_skipL (A : BaseCom dim) : Related (Com.useq Com.cskip A) A :=
  ⟨fun _ ↦ rfl, fun _ ↦ by simp only [ComFresh, true_and]⟩

theorem rel_skipR (A : BaseCom dim) : Related (Com.useq A Com.cskip) A :=
  ⟨fun _ ↦ rfl, fun _ ↦ by simp only [ComFresh, and_true]⟩

theorem rel_meas (n : Nat) (h : Related A A') :
    Related (Com.meas n A Com.cskip) (Com.meas n A' Com.cskip) :=
  ⟨fun ρ ↦ by simp only [c_eval_meas, h.1], fun w ↦ by simp only [ComFresh, h.2 w]⟩

theorem choose_family {n : Nat} {P : Nat → BaseCom dim → Prop} (h : ∀ k < n, ∃ Y, P k Y) :
    ∃ Y : Nat → BaseCom dim, ∀ k < n, P k (Y k) := by
  classical
  refine ⟨fun k ↦ if hk : k < n then Classical.choose (h k hk) else Com.cskip, fun k hk ↦ ?_⟩
  simp only [hk, dite_eq_left]
  exact Classical.choose_spec (h k hk)

end Rel

/-! ## Relations the regrouping preserves -/

/-- **A relation on commands that the regrouping preserves**: an equivalence, a congruence for
sequences and record branches, with sequences associative and `skip` their unit. -/
structure SeqCongr (R : BaseCom dim → BaseCom dim → Prop) : Prop where
  refl : ∀ A, R A A
  symm : ∀ {A B}, R A B → R B A
  trans : ∀ {A B C}, R A B → R B C → R A C
  seq : ∀ {A A' B B'}, R A A' → R B B' → R (Com.useq A B) (Com.useq A' B')
  assoc : ∀ A B C, R (Com.useq (Com.useq A B) C) (Com.useq A (Com.useq B C))
  skipL : ∀ A, R (Com.useq Com.cskip A) A
  skipR : ∀ A, R (Com.useq A Com.cskip) A
  meas : ∀ (n : Nat) {A A'}, R A A' → R (Com.meas n A Com.cskip) (Com.meas n A' Com.cskip)

namespace SeqCongr

variable {R : BaseCom dim → BaseCom dim → Prop}

theorem foldl (hR : SeqCongr R) (X Y : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (S S' : BaseCom dim), R S S' → (∀ k ∈ ks, R (X k) (Y k)) →
      R (ks.foldl (fun acc k ↦ Com.useq acc (X k)) S)
        (ks.foldl (fun acc k ↦ Com.useq acc (Y k)) S')
  | [], _, _, h, _ => h
  | k :: ks, S, S', h, hk =>
      foldl hR X Y ks _ _ (hR.seq h (hk k (by simp))) (fun j hj ↦ hk j (by simp [hj]))

theorem foldr (hR : SeqCongr R) (X Y : Nat → BaseCom dim) :
    ∀ (ks : List Nat), (∀ k ∈ ks, R (X k) (Y k)) →
      R (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
        (ks.foldr (fun k acc ↦ Com.useq (Y k) acc) Com.cskip)
  | [], _ => hR.refl _
  | k :: ks, hk =>
      hR.seq (hk k (by simp)) (foldr hR X Y ks (fun j hj ↦ hk j (by simp [hj])))

end SeqCongr

/-- `Related` is such a relation. -/
theorem relatedCongr : SeqCongr (Related (dim := dim)) where
  refl := Related.refl
  symm := rel_symm
  trans := rel_trans
  seq := rel_seq
  assoc := rel_assoc
  skipL := rel_skipL
  skipR := rel_skipR
  meas n _ _ h := rel_meas n h

/-! ## The regrouping is sound -/

/-- **Sources equal up to association and `skip` units execute to commands in any relation the
regrouping preserves**, in both directions, at every parameter point and offset. -/
theorem SrcEquiv.sound_of {R : BaseCom dim → BaseCom dim → Prop} (hR : SeqCongr R)
    {c c' : Circ} (h : SrcEquiv c c') :
    (∀ env off (C : BaseCom dim), GAt gs ae dim env off c C →
      ∃ C', GAt gs ae dim env off c' C' ∧ R C C') ∧
    (∀ env off (C' : BaseCom dim), GAt gs ae dim env off c' C' →
      ∃ C, GAt gs ae dim env off c C ∧ R C' C) := by
  induction h with
  | refl c => exact ⟨fun _ _ C h ↦ ⟨C, h, hR.refl C⟩, fun _ _ C h ↦ ⟨C, h, hR.refl C⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · obtain ⟨B, hB, r1⟩ := ih1.1 env off C h
        obtain ⟨C', hC', r2⟩ := ih2.1 env off B hB
        exact ⟨C', hC', hR.trans r1 r2⟩
      · obtain ⟨B, hB, r1⟩ := ih2.2 env off C h
        obtain ⟨C', hC', r2⟩ := ih1.2 env off B hB
        exact ⟨C', hC', hR.trans r1 r2⟩
  | assoc a b c =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · obtain ⟨AB, Cc, hab, hc, rfl⟩ := h.seq_inv
        obtain ⟨A, B, ha, hb, rfl⟩ := hab.seq_inv
        exact ⟨_, ha.seq (hb.seq hc), hR.assoc A B Cc⟩
      · obtain ⟨A, BC, ha, hbc, rfl⟩ := h.seq_inv
        obtain ⟨B, Cc, hb, hc, rfl⟩ := hbc.seq_inv
        exact ⟨_, (ha.seq hb).seq hc, hR.symm (hR.assoc A B Cc)⟩
  | skipL a =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · obtain ⟨S, A, hs, ha, rfl⟩ := h.seq_inv
        rw [hs.skip_inv]
        exact ⟨A, ha, hR.skipL A⟩
      · exact ⟨_, (GAt.skip env off).seq h, hR.symm (hR.skipL C)⟩
  | skipR a =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · obtain ⟨A, S, ha, hs, rfl⟩ := h.seq_inv
        rw [hs.skip_inv]
        exact ⟨A, ha, hR.skipR A⟩
      · exact ⟨_, h.seq (GAt.skip env off), hR.symm (hR.skipR C)⟩
  | seq _ _ iha ihb =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · obtain ⟨A, B, ha, hb, rfl⟩ := h.seq_inv
        obtain ⟨A₁, ha₁, ra⟩ := iha.1 env off A ha
        obtain ⟨B₁, hb₁, rb⟩ := ihb.1 env off B hb
        exact ⟨_, ha₁.seq hb₁, hR.seq ra rb⟩
      · obtain ⟨A, B, ha, hb, rfl⟩ := h.seq_inv
        obtain ⟨A₁, ha₁, ra⟩ := iha.2 env off A ha
        obtain ⟨B₁, hb₁, rb⟩ := ihb.2 env off B hb
        exact ⟨_, ha₁.seq hb₁, hR.seq ra rb⟩
  | cif k _ ih =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · obtain ⟨B, hb, rfl⟩ := GAt.cif_iff.mp h
        obtain ⟨B₁, hb₁, r⟩ := ih.1 env off B hb
        exact ⟨_, GAt.cif_iff.mpr ⟨B₁, hb₁, rfl⟩, hR.meas _ r⟩
      · obtain ⟨B, hb, rfl⟩ := GAt.cif_iff.mp h
        obtain ⟨B₁, hb₁, r⟩ := ih.2 env off B hb
        exact ⟨_, GAt.cif_iff.mpr ⟨B₁, hb₁, rfl⟩, hR.meas _ r⟩
  | embed o _ ih =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · obtain ⟨C₁, h₁, r⟩ := ih.1 env _ C (GAt.embed_iff.mp h)
        exact ⟨C₁, GAt.embed_iff.mpr h₁, r⟩
      · obtain ⟨C₁, h₁, r⟩ := ih.2 env _ C (GAt.embed_iff.mp h)
        exact ⟨C₁, GAt.embed_iff.mpr h₁, r⟩
  | ite p _ _ ihx ihy =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · rw [GAt.ite_iff] at h
        cases hp : p.eval env ae <;> simp only [hp] at h
        · obtain ⟨C₁, h₁, r⟩ := ihy.1 env off C h
          exact ⟨C₁, GAt.ite_iff.mpr (by simpa [hp] using h₁), r⟩
        · obtain ⟨C₁, h₁, r⟩ := ihx.1 env off C h
          exact ⟨C₁, GAt.ite_iff.mpr (by simpa [hp] using h₁), r⟩
      · rw [GAt.ite_iff] at h
        cases hp : p.eval env ae <;> simp only [hp] at h
        · obtain ⟨C₁, h₁, r⟩ := ihy.2 env off C h
          exact ⟨C₁, GAt.ite_iff.mpr (by simpa [hp] using h₁), r⟩
        · obtain ⟨C₁, h₁, r⟩ := ihx.2 env off C h
          exact ⟨C₁, GAt.ite_iff.mpr (by simpa [hp] using h₁), r⟩
  | forRange v lo hi _ ih =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp h
        obtain ⟨Y, hY⟩ := choose_family (fun k hk ↦ ih.1 _ off (X k) (hX k hk))
        exact ⟨_, GAt.forRange_iff.mpr ⟨Y, fun k hk ↦ (hY k hk).1, rfl⟩,
          hR.foldl X Y _ _ _ (hR.refl _) (fun k hk ↦ (hY k (List.mem_range.mp hk)).2)⟩
      · obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp h
        obtain ⟨Y, hY⟩ := choose_family (fun k hk ↦ ih.2 _ off (X k) (hX k hk))
        exact ⟨_, GAt.forRange_iff.mpr ⟨Y, fun k hk ↦ (hY k hk).1, rfl⟩,
          hR.foldl X Y _ _ _ (hR.refl _) (fun k hk ↦ (hY k (List.mem_range.mp hk)).2)⟩
  | forRangeH v lo hi _ ih =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · obtain ⟨X, hX, rfl⟩ := GAt.forRangeH_iff.mp h
        obtain ⟨Y, hY⟩ := choose_family (fun k hk ↦ ih.1 _ off (X k) (hX k hk))
        exact ⟨_, GAt.forRangeH_iff.mpr ⟨Y, fun k hk ↦ (hY k hk).1, rfl⟩,
          hR.foldr X Y _ (fun k hk ↦ (hY k (List.mem_range.mp hk)).2)⟩
      · obtain ⟨X, hX, rfl⟩ := GAt.forRangeH_iff.mp h
        obtain ⟨Y, hY⟩ := choose_family (fun k hk ↦ ih.2 _ off (X k) (hX k hk))
        exact ⟨_, GAt.forRangeH_iff.mpr ⟨Y, fun k hk ↦ (hY k hk).1, rfl⟩,
          hR.foldr X Y _ (fun k hk ↦ (hY k (List.mem_range.mp hk)).2)⟩
  | parUnfold v n k q b =>
      exact ⟨fun env off C h ↦ ⟨C, GAt.cifPar_unfold.mp h, hR.refl C⟩,
        fun env off C h ↦ ⟨C, GAt.cifPar_unfold.mpr h, hR.refl C⟩⟩
  | forRangeDown v hi _ ih =>
      refine ⟨fun env off C h ↦ ?_, fun env off C h ↦ ?_⟩
      · obtain ⟨X, hX, rfl⟩ := GAt.forRangeDown_iff.mp h
        obtain ⟨Y, hY⟩ := choose_family (fun k hk ↦ ih.1 _ off (X k) (hX k hk))
        exact ⟨_, GAt.forRangeDown_iff.mpr ⟨Y, fun k hk ↦ (hY k hk).1, rfl⟩,
          hR.foldl X Y _ _ _ (hR.refl _)
            (fun k hk ↦ (hY k (List.mem_range.mp (List.mem_reverse.mp hk))).2)⟩
      · obtain ⟨X, hX, rfl⟩ := GAt.forRangeDown_iff.mp h
        obtain ⟨Y, hY⟩ := choose_family (fun k hk ↦ ih.2 _ off (X k) (hX k hk))
        exact ⟨_, GAt.forRangeDown_iff.mpr ⟨Y, fun k hk ↦ (hY k hk).1, rfl⟩,
          hR.foldl X Y _ _ _ (hR.refl _)
            (fun k hk ↦ (hY k (List.mem_range.mp (List.mem_reverse.mp hk))).2)⟩

/-- **Sources equal up to association and `skip` units execute to related channels**, in
both directions, at every parameter point and offset. -/
theorem SrcEquiv.sound {c c' : Circ} (h : SrcEquiv c c') :
    (∀ env off (C : BaseCom dim), GAt gs ae dim env off c C →
      ∃ C', GAt gs ae dim env off c' C' ∧ Related C C') ∧
    (∀ env off (C' : BaseCom dim), GAt gs ae dim env off c' C' →
      ∃ C, GAt gs ae dim env off c C ∧ Related C' C) :=
  h.sound_of relatedCongr

end FormalRV.Descent.Passes
