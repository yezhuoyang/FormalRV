import FormalRV.Compile.Passes.Layout.LayoutSim

/-!
# Kernels of the statements L5 emits

Every program L5 emits acts on idle-seam branches as a `Kernel`: a function of the branch's
classical configuration choosing output configurations, each with an additive map on the
quantum part.  This is what lets a simulation proof replace a long branch list by a short one
with the same mixture and keep going (`simR_follow`).  The surgery block's kernel is assembled
from the per-statement lemmas of `SurgeryTemplate.lean`.

§4 composes simulations: after one another (`simKR_follow`), and over the trips of a loop
(`simKR_runIndices`, an invariant preserved by every trip).  §5 evaluates the loops of zero or
one trip that the parameter-branch and descending-loop rules emit.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.AddressedPauliMatrix (Density)
open scoped Kronecker

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ## §1. Composing guarded kernels -/

omit [Fintype d] [DecidableEq d] in
theorem implementsOn_follow {P Q : Config → Prop} {f g : Step d} {K J : Kernel d}
    (hf : ImplementsOn P f K) (hg : ImplementsOn Q g J) (hPQ : ∀ c, P c → ∀ p ∈ K c, Q p.1) :
    ImplementsOn P (fun s ↦ follow (f s) g) (K.andThen J) := by
  intro s hs
  simp only [follow, hf s hs]
  rw [collect_implementsOn hg _ ?_, Kernel.apply_andThen]
  intro t ht
  simp only [Kernel.apply, List.mem_map] at ht
  obtain ⟨p, hp, rfl⟩ := ht
  exact hPQ s.config hs p hp

omit [Fintype d] [DecidableEq d] in
theorem implementsOn_mono {P P' : Config → Prop} {f : Step d} {K : Kernel d}
    (h : ImplementsOn P f K) (hP : ∀ c, P' c → P c) : ImplementsOn P' f K :=
  fun s hs ↦ h s (hP _ hs)

/-- A seam predicate every output of a kernel satisfies, from inputs satisfying another. -/
def Carries (K : Kernel d) (P Q : Config → Prop) : Prop := ∀ c, P c → ∀ p ∈ K c, Q p.1

omit [Fintype d] [DecidableEq d] in
theorem carries_andThen {K J : Kernel d} {P Q R : Config → Prop} (hK : Carries K P Q)
    (hJ : Carries J Q R) : Carries (K.andThen J) P R := by
  intro c hc q hq
  simp only [Kernel.andThen, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨p, hp, r, hr, rfl⟩ := hq
  exact hJ p.1 (hK c hc p hp) r hr

omit [Fintype d] [DecidableEq d] in
theorem carries_relabel_id (P : Config → Prop) : Carries (Kernel.relabel (d := d) id) P P := by
  intro c hc p hp
  simp only [Kernel.relabel, List.mem_singleton] at hp
  subst hp; exact hc

theorem schedule_carries_seam (σ : Seam) :
    ∀ sched : List (Q d × (Bool → Config → Config)),
      (∀ p ∈ sched, ∀ b c, (p.2 b c).seam = c.seam) →
        Carries (Kernel.schedule sched) (fun c ↦ c.seam = σ) (fun c ↦ c.seam = σ)
  | [], _ => carries_relabel_id _
  | (O, τ) :: rest, h => by
      show Carries ((Kernel.measure O τ).andThen (Kernel.schedule rest)) _ _
      refine carries_andThen (Q := fun c ↦ c.seam = σ) ?_
        (schedule_carries_seam σ rest (fun p hp ↦ h p (List.mem_cons_of_mem _ hp)))
      intro c hc p hp
      simp only [Kernel.measure, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simpa [hc] using h (O, τ) (List.mem_cons_self ..) _ c

/-! ## §2. The pieces of the surgery block -/

/-- `prepare |+>` on the helper. -/
noncomputable def Kernel.prep (h : Nat) : Kernel d := fun c ↦
  [({ c with seam := .prepared h }, fun q ↦ discardAncilla q ⊗ₖ plusState)]

omit [Fintype d] [DecidableEq d] in
theorem Kernel.prep_additive (h : Nat) :
    (Kernel.prep (d := d) h).Additive := by
  intro c p hp x y
  simp only [Kernel.prep, List.mem_singleton] at hp
  subst hp
  simp only [discardAncilla_add, Matrix.add_kronecker]

/-- `merge`: open the seam, then the merge schedule. -/
noncomputable def Kernel.merge (name : String)
    (target : List GroundFactor) (h : Nat) (sched : List (Q d × (Bool → Config → Config))) :
    Kernel d :=
  (Kernel.relabel fun c ↦ { c with seam := .merged name target h }).andThen (Kernel.schedule sched)

theorem Kernel.merge_additive (name : String) (target : List GroundFactor) (h : Nat)
    (sched : List (Q d × (Bool → Config → Config))) :
    (Kernel.merge name target h sched).Additive :=
  Kernel.andThen_additive (Kernel.relabel_additive _) (Kernel.schedule_additive sched)

/-! ## §3. The block -/

variable (M : Model d) (env : Env) (call : CallAlgebra d)

theorem implementsOn_seq {P Q : Config → Prop} {a b : Prog} {K J : Kernel d}
    (ha : ImplementsOn P (runBody M call env a) K) (hb : ImplementsOn Q (runBody M call env b) J)
    (hPQ : Carries K P Q) :
    ImplementsOn P (runBody M call env (.seq a b)) (K.andThen J) := by
  have := implementsOn_follow ha hb hPQ
  intro s hs
  rw [runBody_seq]
  exact this s hs

theorem implementsOn_stmt_pure (i : Stmt) (hi : stmt M env i = pureStep) (P : Config → Prop) :
    ImplementsOn P (runBody M call env (.stmt i)) (Kernel.relabel id) := by
  intro s _
  rw [runBody_stmt, hi]; rfl

/-- The kernel of the whole surgery block, from an idle seam. -/
noncomputable def blockKernel (target : LTarget) (m : MergedBlock) (P : Matrix d d ℂ) (R : Nat)
    (syndrome : Band) : Kernel d :=
  let h := env.physAt m.manc.lo
  let checks := (parentBlocks (env.target target)).flatMap M.checks
  ((((Kernel.relabel id).andThen (Kernel.prep h)).andThen (Kernel.relabel id)).andThen
    (((((Kernel.merge m.mname (env.target target) h
        (mergeSchedule P (env.recAt m.mout.lo) R)).andThen
      (Kernel.schedule (extractSchedule checks (env.synAt syndrome.lo)
        (R * checks.length)))).andThen
      (Kernel.relabel id)).andThen (Kernel.relabel id)).andThen Kernel.split))

theorem blockKernel_additive (target : LTarget) (m : MergedBlock) (P : Matrix d d ℂ) (R : Nat)
    (syndrome : Band) : (blockKernel M env target m P R syndrome).Additive := by
  simp only [blockKernel]
  refine Kernel.andThen_additive (Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.relabel_additive _) (Kernel.prep_additive _)) (Kernel.relabel_additive _)) ?_
  exact Kernel.andThen_additive (Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.andThen_additive (Kernel.merge_additive _ _ _ _) (Kernel.schedule_additive _))
    (Kernel.relabel_additive _)) (Kernel.relabel_additive _)) Kernel.split_additive

/-- **The block is its kernel on idle branches**, and releases the helper. -/
theorem block_implements (target : LTarget) (m : MergedBlock) (rounds : IdxExpr)
    (syndrome parent : Band) (P : Matrix d d ℂ) (hP : M.logical (env.target target) = some P)
    (R : Nat) (hRpos : 0 < R)
    (hout : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R)
    (hhelper : env.eval m.manc.hi = env.eval m.manc.lo + 1)
    (hrounds : env.eval rounds = R)
    (hsyn : env.eval syndrome.hi - env.eval syndrome.lo =
      R * ((parentBlocks (env.target target)).flatMap M.checks).length)
    (hfan : m.fan = none := by rfl) :
    ImplementsOn (fun c ↦ c.seam = .idle)
        (runBody M call env (surgeryBlock target m rounds syndrome parent))
        (blockKernel M env target m P R syndrome) ∧
      Carries (blockKernel M env target m P R syndrome) (fun c ↦ c.seam = .idle)
        (fun c ↦ c.seam = .idle) := by
  set h := env.physAt m.manc.lo
  set tgt := env.target target
  let merged : Config → Prop := fun c ↦ c.seam = .merged m.mname tgt h
  -- prefix: alloc; prepare |+>; alloc
  have hpre : ImplementsOn (fun c ↦ c.seam = .idle)
      (runBody M call env (.seq (.seq (.stmt (.alloc .phys m.manc)) (.stmt (.prepPlus m.manc)))
        (.stmt (.alloc .phys m.mcheckAnc))))
      (((Kernel.relabel (d := d) id).andThen (Kernel.prep h)).andThen (Kernel.relabel id)) := by
    refine implementsOn_seq M env call (Q := fun c ↦ c.seam = .prepared h) ?_
      (implementsOn_stmt_pure M env call _ (stmt_alloc M env _ _) _) ?_
    · refine implementsOn_seq M env call (Q := fun c ↦ c.seam = .idle)
        (implementsOn_stmt_pure M env call _ (stmt_alloc M env _ _) _) ?_ (carries_relabel_id _)
      intro s hs
      rw [runBody_stmt, stmt_prepPlus M env m.manc s hs hhelper]; rfl
    · refine carries_andThen (carries_relabel_id _) ?_
      intro c _ p hp
      simp only [Kernel.prep, List.mem_singleton] at hp
      subst hp; rfl
  have hpreC : Carries (((Kernel.relabel (d := d) id).andThen (Kernel.prep h)).andThen
      (Kernel.relabel id))
      (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .prepared h) := by
    refine carries_andThen (carries_andThen (carries_relabel_id _) ?_) (carries_relabel_id _)
    intro c _ p hp
    simp only [Kernel.prep, List.mem_singleton] at hp
    subst hp; rfl
  -- merge
  have hmerge : ImplementsOn (fun c ↦ c.seam = .prepared h)
      (runBody M call env (.stmt (.mergeOp target (some m))))
      (Kernel.merge m.mname tgt h (mergeSchedule P (env.recAt m.mout.lo) R)) := by
    intro s hs
    rw [runBody_stmt, stmt_merge M env target m s P hP R hRpos hout hs hfan,
      implements_measureSeq _ _ trivial]
    simp only [Kernel.merge, Kernel.apply, Kernel.andThen, Kernel.relabel, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def, id]
    rfl
  have hmergeC : Carries (Kernel.merge m.mname tgt h (mergeSchedule P (env.recAt m.mout.lo) R))
      (fun c ↦ c.seam = .prepared h) merged := by
    refine carries_andThen (Q := merged) ?_ (schedule_carries_seam _ _ (mergeSchedule_seam P _ R))
    intro c _ p hp
    simp only [Kernel.relabel, List.mem_singleton] at hp
    subst hp; rfl
  -- extract, decodes, split
  have hext := stmt_extract M env target m.mname rounds syndrome parent h R hrounds hsyn
  have hextC := schedule_carries_seam (d := d) (.merged m.mname tgt h) _
    (extractSchedule_seam ((parentBlocks tgt).flatMap M.checks) (env.synAt syndrome.lo)
      (R * ((parentBlocks tgt).flatMap M.checks).length))
  have hsplit := stmt_split M env target m.mname h
  have hsplitC : Carries (Kernel.split (d := d)) merged (fun c ↦ c.seam = .idle) := by
    intro c _ p hp
    simp only [Kernel.split, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  have hinner : ImplementsOn (fun c ↦ c.seam = .prepared h)
      (runBody M call env (.seq (.seq (.seq (.seq (.stmt (.mergeOp target (some m)))
        (.stmt (.extract rounds (some (extractionSite target m.mname syndrome parent)))))
        (.stmt (.decode rounds (some (.cSyn, syndrome)))))
        (.stmt (.decode rounds (some (.cRec, m.mout)))))
        (.stmt (.split (some { sblk := m.mname, yields := target })))))
      ((((Kernel.merge m.mname tgt h (mergeSchedule P (env.recAt m.mout.lo) R)).andThen
        (Kernel.schedule (extractSchedule ((parentBlocks tgt).flatMap M.checks)
          (env.synAt syndrome.lo) (R * ((parentBlocks tgt).flatMap M.checks).length)))).andThen
        (Kernel.relabel id)).andThen (Kernel.relabel id) |>.andThen Kernel.split) := by
    refine implementsOn_seq M env call (Q := merged) ?_ (fun s hs ↦ by
      rw [runBody_stmt]; exact hsplit s hs) ?_
    · refine implementsOn_seq M env call (Q := merged) ?_
        (implementsOn_stmt_pure M env call _ (stmt_decode M env _ _) _) ?_
      · refine implementsOn_seq M env call (Q := merged) ?_
          (implementsOn_stmt_pure M env call _ (stmt_decode M env _ _) _) ?_
        · exact implementsOn_seq M env call (Q := merged) hmerge
            (fun s hs ↦ by rw [runBody_stmt]; exact hext s hs) hmergeC
        · exact carries_andThen hmergeC hextC
      · exact carries_andThen (carries_andThen hmergeC hextC) (carries_relabel_id _)
    · exact carries_andThen (carries_andThen (carries_andThen hmergeC hextC)
        (carries_relabel_id _)) (carries_relabel_id _)
  constructor
  · have hall := implementsOn_seq M env call hpre hinner hpreC
    simpa only [surgeryBlock, blockKernel] using hall
  · simp only [blockKernel]
    exact carries_andThen hpreC (carries_andThen (carries_andThen (carries_andThen
      (carries_andThen hmergeC hextC) (carries_relabel_id _)) (carries_relabel_id _)) hsplitC)

/-! ## §4. Composing simulations -/

section compose

variable {width lw : Nat}

theorem simKR_follow {R R₁ R₂ : SState lw → TState width → Prop}
    {f₁ f₂ : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g₁ g₂ : Step (Fin (2 ^ width))}
    {K₁ K₂ : Kernel (Fin (2 ^ width))} (h₁ : SimKR R R₁ f₁ g₁ K₁) (h₂ : SimKR R₁ R₂ f₂ g₂ K₂) :
    SimKR R R₂ (fun s ↦ FormalRV.QParamPPM.Instrument.follow (f₁ s) f₂)
      (fun t ↦ follow (g₁ t) g₂) (K₁.andThen K₂) := by
  obtain ⟨⟨hK₁, hi₁, hc₁⟩, hp₁⟩ := h₁
  have hc₁' : Carries K₁ (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := hc₁
  have hc₂' : Carries K₂ (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle) := h₂.1.2.2
  refine ⟨⟨Kernel.andThen_additive hK₁ h₂.1.1, implementsOn_follow hi₁ h₂.1.2.1 hc₁',
    carries_andThen hc₁' hc₂'⟩, fun s t hr ↦ ?_⟩
  obtain ⟨S₁, hS₁, hsim₁⟩ := hp₁ s t hr
  obtain ⟨S', hS', _, hsim⟩ := simR_follow h₂ hsim₁
  refine ⟨S', ?_, by rw [Kernel.apply_andThen]; exact hsim⟩
  show FormalRV.QParamPPM.Instrument.follow (f₁ s) f₂ = _
  rw [hS₁]; exact hS'

/-- The empty step simulates itself under any relation that keeps seams idle. -/
theorem simKR_pure {I : SState lw → TState width → Prop} (hI : ∀ s t, I s t → t.seam = .idle) :
    SimKR I I FormalRV.QParamPPM.Instrument.pureStep pureStep (Kernel.relabel id) := by
  refine ⟨⟨Kernel.relabel_additive id, fun s _ ↦ rfl, carries_relabel_id _⟩, fun s t hr ↦ ?_⟩
  refine ⟨[s], rfl, fun u hu ↦ ?_, [t], rfl, .cons hr .nil⟩
  have hu' : u = t := by simpa [Kernel.apply, Kernel.relabel] using! hu
  rw [hu']; exact hI s t hr

/-- The kernel of a loop: its trips' kernels, in order. -/
def chainK {d : Type*} (K : Nat → Kernel d) : List Nat → Kernel d
  | [] => Kernel.relabel id
  | y :: ys => (K y).andThen (chainK K ys)

/-- **Loops.**  If every trip preserves the invariant `I`, so do the trips run in order.  The
source and target trips are paired by position. -/
theorem simKR_runIndices {I : SState lw → TState width → Prop}
    (hI : ∀ s t, I s t → t.seam = .idle)
    {F : Nat → FormalRV.QParamPPM.Instrument.Step (Density lw)} {G : Nat → Step (Fin (2 ^ width))}
    {K : Nat → Kernel (Fin (2 ^ width))} :
    ∀ (xs ys : List Nat), List.Forall₂ (fun x y ↦ SimKR I I (F x) (G y) (K y)) xs ys →
      SimKR I I (FormalRV.QParamPPM.Instrument.runIndices F xs) (runIndices G ys) (chainK K ys)
  | [], [], .nil => simKR_pure hI
  | _ :: xs, _ :: ys, .cons h hs => simKR_follow h (simKR_runIndices hI xs ys hs)

/-- **Loops, with an invariant indexed by trips.**  Trip `j` takes `I j` to `I (j + 1)`; the
target trips are `m, m + 1, …`, and the source trips are paired with them by position. -/
theorem simKR_runRange {I : Nat → SState lw → TState width → Prop}
    (hI : ∀ j s t, I j s t → t.seam = .idle)
    {F : Nat → FormalRV.QParamPPM.Instrument.Step (Density lw)} {G : Nat → Step (Fin (2 ^ width))}
    {K : Nat → Kernel (Fin (2 ^ width))} :
    ∀ (n m : Nat) (xs : List Nat),
      List.Forall₂ (fun x y ↦ SimKR (I y) (I (y + 1)) (F x) (G y) (K y)) xs (List.range' m n) →
      SimKR (I m) (I (m + n)) (FormalRV.QParamPPM.Instrument.runIndices F xs)
        (runIndices G (List.range' m n)) (chainK K (List.range' m n))
  | 0, m, xs, h => by
      simp only [List.range'_zero] at h ⊢
      cases h
      simpa using! simKR_pure (hI m)
  | n + 1, m, xs, h => by
      rw [List.range'_succ] at h ⊢
      cases h with
      | cons hx hs =>
          have := simKR_runRange hI n (m + 1) _ hs
          rw [show m + 1 + n = m + (n + 1) by omega] at this
          exact simKR_follow hx this

end compose

/-! ## §5. Loops of zero and one trip -/

omit [Fintype d] [DecidableEq d] in
theorem follow_pureStep : ∀ r : Result d, follow r pureStep = r
  | .error _ => rfl
  | .ok ss => by
      show collect pureStep ss = .ok ss
      induction ss with
      | nil => rfl
      | cons s ss ih => simp only [collect, pureStep, ih, List.singleton_append]

theorem runBody_forRange (v : String) (lo hi : IdxExpr) (q : Prog) :
    runBody M call env (.forRange v lo hi q) =
      runIndices (fun j ↦ runBody M call (env.bind v (env.eval lo + j)) q)
        (List.range (env.eval hi - env.eval lo)) := rfl

theorem runBody_forRange_zero (v : String) (lo hi : IdxExpr) (q : Prog)
    (h : env.eval hi - env.eval lo = 0) : runBody M call env (.forRange v lo hi q) = pureStep := by
  rw [runBody_forRange, h]; rfl

theorem runBody_forRange_one (v : String) (lo hi : IdxExpr) (q : Prog)
    (h : env.eval hi - env.eval lo = 1) :
    runBody M call env (.forRange v lo hi q) = runBody M call (env.bind v (env.eval lo)) q := by
  rw [runBody_forRange, h]
  funext s
  show follow (runBody M call (env.bind v (env.eval lo + 0)) q s) pureStep = _
  rw [follow_pureStep, Nat.add_zero]

end FormalRV.Compile.Passes.Layout
