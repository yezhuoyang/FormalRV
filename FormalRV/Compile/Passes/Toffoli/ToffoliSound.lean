import FormalRV.Compile.Passes.Toffoli.ToffoliSource
import FormalRV.Compile.Passes.Ccz.CczSound

/-!
# A-Toffoli: the pairing and what the program writes

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.12.  `Lays.toffoli` lays ppmc’s `CCX(a, b, t)` out as
the program `toffV`. The pattern and the program have the same successful runs up to the pattern’s
records and ports, which the rule hides: every pattern branch, its ports reset, is a fixed multiple
of the program branch it is paired with (`toffPhi`, `toffPart`), the parts of every program branch sum
to one (`toff_fibre`), and a simulation moves along such a pairing (`simR_transfer`). This module
proves those facts and what the laid-out program writes and prepares (`toffV_written`,
`toffV_pmasks`, `toffVR_written`, `toffVR_pmasks`); `ToffoliSoundM.simK_toffoli` is the simulation.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.WireView (Wiring OffWire resets wireOp)

/-! ## §1. Moving a simulation along a pairing -/

theorem forall₂_map_nodup {α β κ : Type*} [DecidableEq κ] {R : α → β → Prop} {f : κ → α}
    (b₀ : β) : ∀ {J : List κ} {T : List β}, J.Nodup → List.Forall₂ R (J.map f) T →
      ∃ g : κ → β, T = J.map g ∧ ∀ j ∈ J, R (f j) (g j)
  | [], [], _, .nil => ⟨fun _ ↦ b₀, rfl, by simp⟩
  | j :: J, t :: T, hnd, .cons hr hF => by
      obtain ⟨g, hT, hg⟩ := forall₂_map_nodup b₀ (List.nodup_cons.mp hnd).2 hF
      have hj : j ∉ J := (List.nodup_cons.mp hnd).1
      refine ⟨Function.update g j t, ?_, ?_⟩
      · rw [List.map_cons, Function.update_self, hT]
        congr 1
        exact List.map_congr_left fun j₂ hj₂ ↦
          (Function.update_of_ne (fun h : j₂ = j ↦ hj (h ▸ hj₂)) _ _).symm
      · intro j₂ hj₂
        rcases List.mem_cons.mp hj₂ with rfl | hj₂
        · rw [Function.update_self]; exact hr
        · rw [Function.update_of_ne (fun h : j₂ = j ↦ hj (h ▸ hj₂))]; exact hg j₂ hj₂

variable {width lw : Nat}

/-- **A simulation of a program’s branches is one of branches paired with parts of them**: each
source branch `sf i` takes the part `r i` of the program branch `vf (φ i)`’s target, and the
parts of every program branch sum to one. -/
theorem simR_transfer {ι κ : Type*} [DecidableEq κ] {R : SState lw → TState width → Prop}
    (I : List ι) (sf : ι → SState lw) (J : List κ) (hJ : J.Nodup) (vf : κ → SState lw)
    {T : List (TState width)} (t₀ : TState width) (h : SimR R (J.map vf) T) (φ : ι → κ)
    (hφ : ∀ i ∈ I, φ i ∈ J) (r : ι → ℂ)
    (hsum : ∀ j ∈ J, ((I.filter (fun i ↦ decide (φ i = j))).map r).sum = 1)
    (hrel : ∀ i ∈ I, ∀ t : TState width, R (vf (φ i)) t →
      R (sf i) (t.config.with (r i • t.quantum))) :
    SimR R (I.map sf) T := by
  obtain ⟨hidle, T', hmix, hF⟩ := h
  obtain ⟨tf, rfl, htf⟩ := forall₂_map_nodup t₀ hJ hF
  exact simR_reassign I sf J hJ tf hmix hidle φ hφ r hsum
    (fun i hi ↦ hrel i hi _ (htf _ (hφ i hi)))

/-! ## §2. The pairing -/

theorem prodL_nodup {α : Type*} : ∀ (Ls : List (List α)), (∀ L ∈ Ls, L.Nodup) → (prodL Ls).Nodup
  | [], _ => by simp [prodL]
  | L :: Ls, h => by
      simp only [prodL]
      have ih := prodL_nodup Ls (fun L₂ hL₂ ↦ h L₂ (List.mem_cons_of_mem _ hL₂))
      rw [List.nodup_flatMap]
      refine ⟨fun a _ ↦ ih.map List.cons_injective, ?_⟩
      refine (h L (List.mem_cons_self ..)).imp fun {a b} hab ↦ ?_
      intro x hxa hxb
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hxa
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hxb
      exact hab (List.cons.inj hv).1.symm

/-- An optional quarter’s outcomes, present when `b`. -/
def optIb (b : Bool) : List (Option (Bool × Bool)) :=
  if b then Fusion.quadB.map some else [none]

/-- The pairing: a pattern branch to the program branch it takes a part of; the outcomes of a
consumed `Q(X_t)` become the program’s negative quarter’s when its bracket is absent. -/
def toffPhi (preP postP : Bool) (i : Fusion.SIdx) : Fusion.VIdx :=
  (if preP then none else some i.2.1, i.2.2.1, if postP then none else some i.2.2.2.1)

/-- The part each pattern branch takes: `1/16` for each present bracket. -/
noncomputable def toffPart (preP postP : Bool) : ℂ :=
  (if preP then 1 / 16 else 1) * (if postP then 1 / 16 else 1)

theorem sum_ind {M : List (List Fusion.TBits)} (hM : M.Nodup) {m₁ : List Fusion.TBits}
    (hm₁ : m₁ ∈ M) (c : ℂ) : (M.map fun m ↦ if m = m₁ then c else 0).sum = c := by
  rw [← List.sum_toFinset _ hM, Finset.sum_ite_eq']
  simp [List.mem_toFinset.mpr hm₁]

theorem ite_and3 {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] (c : ℂ) :
    (if A ∧ B ∧ C then c else 0) = if B then (if A ∧ C then c else 0) else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

theorem sum_flatMap₀ {α : Type*} (l : List α) (f : α → List ℂ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem sum_ite_const {α : Type*} (l : List α) (B : Prop) [Decidable B] (f : α → ℂ) :
    (l.map fun x ↦ if B then f x else 0).sum = if B then (l.map f).sum else 0 := by
  by_cases hB : B <;> simp [hB]

/-- **The parts of every program branch sum to one.** -/
theorem toff_fibre {M : List (List Fusion.TBits)} (hM : M.Nodup) (preP postP : Bool)
    (j : Fusion.VIdx)
    (hj : j ∈ (optIb (!preP)).flatMap fun n₁ ↦ M.flatMap fun m ↦
      (optIb (!postP)).map fun n₂ ↦ (n₁, m, n₂)) :
    ((((optIb preP).flatMap fun o₀ ↦ Fusion.quadB.flatMap fun o₁ ↦ M.flatMap fun m ↦
        Fusion.quadB.flatMap fun o₂ ↦ (optIb postP).map fun o₃ ↦
          ((o₀, o₁, m, o₂, o₃) : Fusion.SIdx)).filter
        (fun i ↦ decide (toffPhi preP postP i = j))).map fun _ ↦ toffPart preP postP).sum = 1 := by
  obtain ⟨n₃, m₃, n₄⟩ := j
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hj
  obtain ⟨n₅, hn₅, m₅, hm₅, n₆, hn₆, rfl, rfl, rfl⟩ := hj
  rw [sum_filter_ite]
  simp only [List.map_flatMap, sum_flatMap₀, List.map_map, Function.comp_def, toffPhi,
    Prod.mk.injEq, ite_and3, sum_ite_const, sum_ind hM hm₅]
  cases preP <;> cases postP <;>
    simp only [optIb, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
      List.mem_map, List.mem_singleton] at hn₅ hn₆ ⊢
  · obtain ⟨p, hp, rfl⟩ := hn₅
    obtain ⟨p₂, hp₂, rfl⟩ := hn₆
    simp only [Fusion.quadB, List.mem_cons, List.not_mem_nil, or_false] at hp hp₂
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl | rfl <;>
      simp [Fusion.quadB, toffPart]
  · obtain ⟨p, hp, rfl⟩ := hn₅
    subst hn₆
    simp only [Fusion.quadB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [Fusion.quadB, toffPart] <;> norm_num
  · subst hn₅
    obtain ⟨p₂, hp₂, rfl⟩ := hn₆
    simp only [Fusion.quadB, List.mem_cons, List.not_mem_nil, or_false] at hp₂
    rcases hp₂ with rfl | rfl | rfl | rfl <;> simp [Fusion.quadB, toffPart] <;> norm_num
  · subst hn₅ hn₆
    simp [Fusion.quadB, toffPart]
    norm_num

/-! ## §3. What the laid-out program writes and prepares -/

theorem writtenBy_leavesV (cs : String → List IdxExpr → IdxExpr → List CSite) :
    ∀ ls : List VLeaf, writtenBy cs (leavesV ls) = ls.flatMap fun l ↦ writtenBy cs (.leaf l)
  | [] => rfl
  | l :: ls => by simp only [leavesV, writtenBy, writtenBy_leavesV cs ls, List.flatMap_cons]

theorem pmasksBy_leavesV (pcs : String → List IdxExpr → IdxExpr → List IdxExpr) :
    ∀ ls : List VLeaf, pmasksBy pcs (leavesV ls) = ls.flatMap fun l ↦ pmasksBy pcs (.leaf l)
  | [] => rfl
  | l :: ls => by simp only [leavesV, pmasksBy, pmasksBy_leavesV pcs ls, List.flatMap_cons]

/-- The program writes only the pattern’s records. -/
theorem toffV_written (sums : String → Option GSum) {a b t : LFactor} {pre : Option Quart}
    {x₁ : Quart} {us : List TUnit} {ns : List Quart} {x₂ : Quart} {post : Option Quart} :
    ∀ w ∈ written sums (toffV a b t pre x₁ us ns x₂ post), w ∈ toffRecords pre x₁ us ns x₂ post := by
  intro w hw
  simp only [written, toffV, writtenBy_leavesV, toffVLeaves, List.flatMap_append,
    List.mem_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hw
  rcases hw with (hw | hw) | hw
  · cases pre with
    | some _ => simp [negLeaves] at hw
    | none =>
        simp [negLeaves, injectLeaves, writtenBy] at hw
        rcases hw with rfl | rfl <;> simp [toffRecords, Quart.records]
  · simp only [writtenBy] at hw
    simp [toffRecords, hw]
  · cases post with
    | some _ => simp [negLeaves] at hw
    | none =>
        simp [negLeaves, injectLeaves, writtenBy] at hw
        rcases hw with rfl | rfl <;> simp [toffRecords, Quart.records]

/-- The program’s port masks hide only the pattern’s ports. -/
theorem toffV_pmasks (sums : String → Option GSum) (env : Env) {a b t : LFactor}
    {pre : Option Quart} {x₁ : Quart} {us : List TUnit} {ns : List Quart} {x₂ : Quart}
    {post : Option Quart} (hpfree : (toffPorts pre x₁ us ns x₂ post).all srcFree = true) :
    ∀ m ∈ pmasks sums (toffV a b t pre x₁ us ns x₂ post), ∀ i, m.hides env i →
      ∃ e ∈ toffPorts pre x₁ us ns x₂ post, i = env.eval e := by
  have hfree : ∀ e ∈ toffPorts pre x₁ us ns x₂ post, srcFree e = true :=
    fun e he ↦ List.all_eq_true.mp hpfree e he
  have hq : ∀ (x : Quart), x.a ∈ toffPorts pre x₁ us ns x₂ post →
      ∀ m ∈ pmasksBy (pcallSlots sums) (leavesV (injectLeaves [.data t] x.a x.r₀ x.r₁ true)),
        ∀ i, m.hides env i → ∃ e ∈ toffPorts pre x₁ us ns x₂ post, i = env.eval e := by
    intro x hx m hm i hi
    simp only [pmasksBy_leavesV, injectLeaves, List.cons_append, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, ite_true, pmasksBy, List.append_nil,
      List.mem_append, List.not_mem_nil, or_false] at hm
    simp only [FormalRV.Compile.PreparationExecution.arity, List.range_one, List.map_cons,
      List.map_nil, List.mem_singleton, hfree x.a hx, ite_true] at hm
    subst hm
    refine ⟨x.a, hx, ?_⟩
    simp only [PEntry.hides] at hi
    rw [hi]
    cases h : x.a <;> simp [portSlot, h]
  intro m hm i hi
  simp only [pmasks, toffV, pmasksBy_leavesV, toffVLeaves, List.flatMap_append, List.mem_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at hm
  rcases hm with (hm | hm) | hm
  · cases pre with
    | some _ => simp [negLeaves] at hm
    | none =>
        rw [← pmasksBy_leavesV] at hm
        exact hq x₁ (by simp [toffPorts, Quart.ports]) m hm i hi
  · simp only [pmasksBy, List.mem_map] at hm
    obtain ⟨e, he, rfl⟩ := hm
    have he₂ : e ∈ toffPorts pre x₁ us ns x₂ post := by simp [toffPorts, he]
    rw [ite_eq_left (hfree e he₂)] at hi
    exact ⟨e, he₂, hi⟩
  · cases post with
    | some _ => simp [negLeaves] at hm
    | none =>
        rw [← pmasksBy_leavesV] at hm
        exact hq x₂ (by simp [toffPorts, Quart.ports]) m hm i hi

/-! ## §4. A-Toffoli -/

theorem optI_optV {dc lw : Nat} (ctx : VContext) :
    ∀ (q : Option Quart) (h : ∀ q₀ ∈ q, dc + ctx.eval q₀.a + 1 ≤ lw),
      Fusion.optI (Fusion.optV dc lw ctx q h) = optIb q.isSome
  | some _, _ => rfl
  | none, _ => rfl

theorem optI_negV {lw : Nat} (x : Fusion.QV lw) :
    ∀ q : Option Quart, Fusion.optI (Fusion.negV x q) = optIb (!q.isSome)
  | some _ => rfl
  | none => rfl

theorem optV_good {dc lw : Nat} (ctx : VContext) :
    ∀ (q : Option Quart) (h : ∀ q₀ ∈ q, dc + ctx.eval q₀.a + 1 ≤ lw),
      ∀ x ∈ Fusion.optV dc lw ctx q h, x.Good dc
  | some q, h, x, hx => by cases hx; exact Fusion.quartV_good ctx q _
  | none, _, x, hx => by cases hx

theorem negV_good {dc lw : Nat} {x : Fusion.QV lw} (hx : x.Good dc) :
    ∀ (q : Option Quart), ∀ y ∈ Fusion.negV x q, y.Good dc
  | some _, y, hy => by cases hy
  | none, y, hy => by cases hy; exact hx

theorem optIb_nodup (b : Bool) : (optIb b).Nodup := by cases b <;> decide

theorem vIdx_nodup {lw : Nat} (n₁ n₂ : Option (Fusion.QV lw)) {M : List (List Fusion.TBits)}
    (hM : M.Nodup) (h₁ : (Fusion.optI n₁).Nodup) (h₂ : (Fusion.optI n₂).Nodup) :
    ((Fusion.optI n₁).flatMap fun o₁ ↦ M.flatMap fun m ↦ (Fusion.optI n₂).map fun o₂ ↦
      ((o₁, m, o₂) : Fusion.VIdx)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun o₁ _ ↦ ?_, h₁.imp fun {x y} hxy ↦ ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun m _ ↦ h₂.map (fun a b h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2), hM.imp fun {x y} hxy ↦ ?_⟩
    intro z hzx hzy
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hzx
    obtain ⟨o₂, -, h⟩ := List.mem_map.mp hzy
    exact hxy (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · intro z hzx hzy
    obtain ⟨m, -, hz⟩ := List.mem_flatMap.mp hzx
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hz
    obtain ⟨m₂, -, hz₂⟩ := List.mem_flatMap.mp hzy
    obtain ⟨o₂, -, h⟩ := List.mem_map.mp hz₂
    exact hxy (Prod.mk.inj h).1.symm

theorem fresh_of_barriers (env : Env) (c : Nat) (recs : List Entry) :
    ∀ W : List CSite, Fresh env c (W.map .barrier ++ recs) → Fresh env c recs
  | [], h => h
  | _ :: W, h => fresh_of_barriers env c recs W h

variable {M : Model (Fin (2 ^ width))} {fam : String} {dc k : Nat} {π : Protocol}
  {nchecks : Nat}

variable (E : Encoding M fam dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width)))
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)

/-! ### The quarters' ports read out (`Readout.toffVR`)

The readout pass on the program's leaves changes what a measured port's leaf is, not what it
writes or means: a readout writes its record as the measurement did, adds one port entry (the
port it reads out), and asks what the measurement asked of its operand. -/

/-- The pass leaves a leaf alone or reads a single measured port out. -/
theorem readoutLeaf_cases (rd : FormalRV.PPM.Prog.PKind → Bool) (L : List IdxExpr) (l : VLeaf) :
    Readout.readoutLeaf rd L l = l ∨ ∃ e kind d, l = .measure [.port e kind] d ∧
      Readout.readoutLeaf rd L l = .readout e kind d := by
  cases l with
  | measure ops dst =>
      rcases ops with _ | ⟨op, tl⟩
      · left; rfl
      · cases op with
        | port e kind =>
            cases tl with
            | nil =>
                by_cases h : (rd kind && L.any fun s ↦
                    decide (FormalRV.Symbolic.norm s = FormalRV.Symbolic.norm e)) = true
                · exact .inr ⟨e, kind, dst, rfl, ite_eq_left h⟩
                · exact .inl (ite_eq_right h)
            | cons _ _ => left; rfl
        | _ => left; rfl
  | _ => left; rfl

theorem writtenBy_readoutLeaf (cs : String → List IdxExpr → IdxExpr → List CSite)
    (rd : FormalRV.PPM.Prog.PKind → Bool) (L : List IdxExpr) (l : VLeaf) :
    writtenBy cs (.leaf (Readout.readoutLeaf rd L l)) = writtenBy cs (.leaf l) := by
  rcases readoutLeaf_cases rd L l with h | ⟨e, kind, d, rfl, h⟩ <;> rw [h] <;> rfl

theorem writtenBy_leavesV_readout (cs : String → List IdxExpr → IdxExpr → List CSite)
    (rd : FormalRV.PPM.Prog.PKind → Bool) :
    ∀ (L : List IdxExpr) (ls : List VLeaf),
      writtenBy cs (leavesV (Readout.readoutLeaves rd L ls)) = writtenBy cs (leavesV ls)
  | _, [] => rfl
  | L, l :: ls => by
      simp only [Readout.readoutLeaves, leavesV, writtenBy, writtenBy_readoutLeaf,
        writtenBy_leavesV_readout cs rd _ ls]

theorem pmasksBy_readoutLeaf (pcs : String → List IdxExpr → IdxExpr → List IdxExpr)
    (rd : FormalRV.PPM.Prog.PKind → Bool) (L : List IdxExpr) (l : VLeaf) (m : PEntry)
    (hm : m ∈ pmasksBy pcs (.leaf (Readout.readoutLeaf rd L l))) :
    m ∈ pmasksBy pcs (.leaf l) ∨ ∃ e kind d, l = .measure [.port e kind] d ∧
      m = (if srcFree e then .mask e else .barrier e) := by
  rcases readoutLeaf_cases rd L l with h | ⟨e, kind, d, rfl, h⟩ <;> rw [h] at hm
  · exact .inl hm
  · simp only [pmasksBy, List.mem_singleton] at hm
    exact .inr ⟨e, kind, d, rfl, hm⟩

theorem pmasksBy_leavesV_readout (pcs : String → List IdxExpr → IdxExpr → List IdxExpr)
    (rd : FormalRV.PPM.Prog.PKind → Bool) :
    ∀ (L : List IdxExpr) (ls : List VLeaf) (m : PEntry),
      m ∈ pmasksBy pcs (leavesV (Readout.readoutLeaves rd L ls)) →
      m ∈ pmasksBy pcs (leavesV ls) ∨ ∃ l ∈ ls, ∃ e kind d, l = .measure [.port e kind] d ∧
        m = (if srcFree e then .mask e else .barrier e)
  | _, [], m, h => by simp [Readout.readoutLeaves, leavesV, pmasksBy] at h
  | L, l :: ls, m, h => by
      simp only [Readout.readoutLeaves, leavesV, pmasksBy, List.mem_append] at h
      rcases h with h | h
      · rcases pmasksBy_readoutLeaf pcs rd L l m h with h | h
        · left; simp only [leavesV, pmasksBy, List.mem_append]; exact .inl h
        · right; exact ⟨l, List.mem_cons_self .., h⟩
      · rcases pmasksBy_leavesV_readout pcs rd _ ls m h with h | ⟨l₂, hl₂, h⟩
        · left; simp only [leavesV, pmasksBy, List.mem_append]; exact .inr h
        · right; exact ⟨l₂, List.mem_cons_of_mem _ hl₂, h⟩

/-- The program with its quarters read out writes only the pattern’s records. -/
theorem toffVR_written (sums : String → Option GSum) {rd : FormalRV.PPM.Prog.PKind → Bool}
    {a b t : LFactor} {pre : Option Quart} {x₁ : Quart} {us : List TUnit} {ns : List Quart}
    {x₂ : Quart} {post : Option Quart} :
    ∀ w ∈ written sums (Readout.toffVR rd a b t pre x₁ us ns x₂ post),
      w ∈ toffRecords pre x₁ us ns x₂ post := by
  intro w hw
  apply toffV_written sums w
  simpa only [written, Readout.toffVR, toffV, writtenBy_leavesV_readout] using! hw

/-- A single measured port of the program is one of the pattern’s ports. -/
theorem toffVLeaves_measured_port {a b t : LFactor} {pre : Option Quart} {x₁ : Quart}
    {us : List TUnit} {ns : List Quart} {x₂ : Quart} {post : Option Quart} {e : IdxExpr}
    {kind : FormalRV.PPM.Prog.PKind} {d : CSite}
    (h : VLeaf.measure [.port e kind] d ∈ toffVLeaves a b t pre x₁ us ns x₂ post) :
    e ∈ toffPorts pre x₁ us ns x₂ post := by
  simp only [toffVLeaves, List.mem_append, List.mem_singleton] at h
  rcases h with (h | h) | h
  · cases pre with
    | some _ => simp [negLeaves] at h
    | none =>
        simp [negLeaves, injectLeaves] at h
        obtain ⟨⟨rfl, -⟩, -⟩ := h
        simp [toffPorts, Quart.ports]
  · cases h
  · cases post with
    | some _ => simp [negLeaves] at h
    | none =>
        simp [negLeaves, injectLeaves] at h
        obtain ⟨⟨rfl, -⟩, -⟩ := h
        simp [toffPorts, Quart.ports]

/-- The port masks of the program with its quarters read out hide only the pattern’s ports. -/
theorem toffVR_pmasks (sums : String → Option GSum) (env : Env)
    {rd : FormalRV.PPM.Prog.PKind → Bool} {a b t : LFactor} {pre : Option Quart} {x₁ : Quart}
    {us : List TUnit} {ns : List Quart} {x₂ : Quart} {post : Option Quart}
    (hpfree : (toffPorts pre x₁ us ns x₂ post).all srcFree = true) :
    ∀ m ∈ pmasks sums (Readout.toffVR rd a b t pre x₁ us ns x₂ post), ∀ i, m.hides env i →
      ∃ e ∈ toffPorts pre x₁ us ns x₂ post, i = env.eval e := by
  intro m hm i hi
  rcases pmasksBy_leavesV_readout (pcallSlots sums) rd [] _ m hm with h | ⟨l, hl, e, kind, d, rfl, rfl⟩
  · exact toffV_pmasks sums env hpfree m h i hi
  · have he := toffVLeaves_measured_port hl
    have hfe : srcFree e = true := List.all_eq_true.mp hpfree e he
    simp only [hfe, ite_true, PEntry.hides] at hi
    exact ⟨e, he, hi⟩

theorem vcalls_leavesV : ∀ ls : List VLeaf, vcalls (leavesV ls) = []
  | [] => rfl
  | _ :: ls => by simp only [leavesV, vcalls, vcalls_leavesV ls, List.nil_append]

theorem vbinders_leavesV : ∀ ls : List VLeaf, vbinders (leavesV ls) = []
  | [] => rfl
  | _ :: ls => by simp only [leavesV, vbinders, vbinders_leavesV ls, List.nil_append]

end FormalRV.Compile.Passes.Layout
