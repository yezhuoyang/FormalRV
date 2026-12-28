import FormalRV.Compile.Passes.Layout.LayoutSoundM
import FormalRV.Compile.Passes.Fuse.FusionL
import FormalRV.Compile.Passes.Fuse.FuseFan
import FormalRV.Compile.Passes.Locality
import FormalRV.Compile.Passes.ExtractBlocks
import FormalRV.Compile.Passes.Layout.LayoutConv

/-!
# The fan-out template over a family range

The pieces of `fuse-fanout` that do not involve the source simulation. The printed frame loop of a
fan-out folds to one product frame when the members' logicals commute
(`QecSemantics.runBody_fanFrames`). The definitions: `surgeryBlockOver`, whose extraction names
the parents `all`, and `fusedBlockFanM`, `fusedBlockM` with that extraction; `stmt`'s extraction
admits it because the parents' blocks contain the merge's (`stmt_extract_over`). The template over
`all` (`block_implements_over`, `blockKernelOver_mix`): the extra blocks are in the codespace and
their checks commute with the merged logical, so the extraction only clears its syndrome bits. The
printed fan surgery is the template over `all` on idle branches (`fanSurgery_implements`), and the
printed fan block is linked to the template (`fanBlockM_sameOk`); `Layout.simKR_of_sameOk` moves a
simulation along that link.
-/

set_option autoImplicit false

/-! ## The frame loop of a fan-out folds to one product frame

The printed fan block corrects the selected targets one at a time:
`for v in [lo, hi): for g in [0, mask): (frame on m₁ t(v); frame on m₃ t(v))`. Conditional frames
leave the records alone, so both bits are the same at every member, and frames by commuting
operators compose to one frame by their product: the loop is `frame on m₁ ts; frame on m₃ ts`,
`ts` the selected targets. -/

namespace FormalRV.Compile.Passes.QecSemantics

open Matrix FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open scoped Kronecker

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- `P` when the bit is set, else `1`. -/
def powB (b : Bool) (P : Matrix d d ℂ) : Matrix d d ℂ := if b then P else 1

omit [DecidableEq d] in
theorem conj_conj (A B : Matrix d d ℂ) (s : State d) : conj A (conj B s) = conj (A * B) s := by
  have h : (A * B) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [conj, h, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem conj_one (s : State d) : conj (1 : Matrix d d ℂ) s = s := by
  simp [conj]

omit [Fintype d] [DecidableEq d] in
theorem selectors_bits (env : Env) (s : State d) (band : Band) :
    selectors env s [.bits .cRec band 0] =
      .ok (parity s.records (env.recAt band.lo) (env.recAt band.hi)) := by
  simp only [selectors, selector]
  cases parity s.records (env.recAt band.lo) (env.recAt band.hi) <;> rfl

/-- A one-bit conditional frame on a represented target. -/
theorem stmt_condFrame_bits (M : Model d) (env : Env) (band : Band) (t : LTarget)
    (P : Matrix d d ℂ) (hP : M.logical (env.target t) = some P) (s : State d) :
    stmt M env (.condFrame [.bits .cRec band 0] t) s =
      .ok [conj (powB (parity s.records (env.recAt band.lo) (env.recAt band.hi)) P) s] := by
  simp only [stmt, selectors_bits]
  cases parity s.records (env.recAt band.lo) (env.recAt band.hi) <;>
    simp [logicalOf, hP, powB, pureStep, conj_one]

/-- Two one-bit conditional frames on the same target, as one conjugation. -/
theorem runBody_frames (M : Model d) (call : CallAlgebra d) (env : Env) (b₁ b₂ : Band)
    (t : LTarget) (P : Matrix d d ℂ) (hP : M.logical (env.target t) = some P) (s : State d) :
    runBody M call env (.seq (.stmt (.condFrame [.bits .cRec b₁ 0] t))
        (.stmt (.condFrame [.bits .cRec b₂ 0] t))) s =
      .ok [conj (powB (parity s.records (env.recAt b₂.lo) (env.recAt b₂.hi)) P *
        powB (parity s.records (env.recAt b₁.lo) (env.recAt b₁.hi)) P) s] := by
  show follow (stmt M env _ s) (fun u ↦ stmt M env _ u) = _
  rw [stmt_condFrame_bits M env b₁ t P hP s]
  simp only [follow, collect, stmt_condFrame_bits M env b₂ t P hP, List.append_nil, conj_conj]
  rfl

theorem powB_commute {P Q : Matrix d d ℂ} (h : Commute P Q) (a b : Bool) :
    Commute (powB a P) (powB b Q) := by
  cases a <;> cases b <;> simp [powB, h]

/-- The rearrangement behind the fold: for commuting `Q` and `R`,
`(Q^a₂ Q^a₁)(R^a₂ R^a₁) = (QR)^a₂ (QR)^a₁`. -/
theorem powB_fold {Q R : Matrix d d ℂ} (h : Commute Q R) (a₁ a₂ : Bool) :
    powB a₂ R * powB a₁ R * (powB a₂ Q * powB a₁ Q) = powB a₂ (Q * R) * powB a₁ (Q * R) := by
  cases a₁ <;> cases a₂ <;> simp only [powB, Bool.false_eq_true, ite_false, ite_true,
    Matrix.one_mul, Matrix.mul_one]
  · rw [h.eq]
  · rw [h.eq]
  · have hRQ : Commute R (Q * Q) := h.symm.mul_right h.symm
    rw [(hRQ.mul_left hRQ).eq, h.symm.mul_mul_mul_comm]

/-- **The frame loop folds.** A loop over `xs` whose trip `j` conjugates by `powB a₂ (Q j) *
powB a₁ (Q j)` (with the same bits at every trip) conjugates by the product, when the `Q j`
commute. -/
theorem runIndices_conj (body : Nat → Step d) (Q : Nat → Matrix d d ℂ)
    (a₁ a₂ : (Nat → Bool) → Bool)
    (hcomm : ∀ i j, Commute (Q i) (Q j)) :
    ∀ (xs : List Nat), (∀ j ∈ xs, ∀ s : State d, body j s = .ok [conj (powB (a₂ s.records) (Q j) *
      powB (a₁ s.records) (Q j)) s]) → ∀ s : State d, runIndices body xs s =
      .ok [conj (powB (a₂ s.records) (xs.map Q).prod * powB (a₁ s.records) (xs.map Q).prod) s]
  | [], _, s => by simp [runIndices, pureStep, powB, conj_one]
  | j :: xs, hbody, s => by
      show follow (body j s) (runIndices body xs) = _
      rw [hbody j (List.mem_cons_self ..) s]
      simp only [follow, collect]
      rw [runIndices_conj body Q a₁ a₂ hcomm xs (fun i hi ↦ hbody i (List.mem_cons_of_mem _ hi))]
      have hrec : (conj (powB (a₂ s.records) (Q j) * powB (a₁ s.records) (Q j)) s).records =
          s.records := rfl
      rw [hrec, conj_conj, List.map_cons, List.prod_cons,
        powB_fold (Commute.list_prod_right _ _ (fun P hP ↦ by
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hP; exact hcomm j i))]
      rfl

/-- **The printed frame loop of a fan-out is one product frame**, on every state. `pt j` is the
environment of member `j`; at a selected member (`mask` reads `1`) the frame target is
represented by `Pv j`, at an unselected one (`mask` reads `0`) the inner loop does not run;
`Q j` is `Pv j` or `1` accordingly and the selected targets' product is represented by their
product, in order. -/
theorem runBody_fanFrames (M : Model d) (call : CallAlgebra d) (env : Env) (v g : String)
    (lo hi mask : IdxExpr) (b₁ b₂ : Band) (t ts : LTarget) (Q : Nat → Matrix d d ℂ)
    (hmask : ∀ j < env.eval hi - env.eval lo,
      (env.bind v (env.eval lo + j)).eval mask = 0 ∧ Q j = 1 ∨
      (env.bind v (env.eval lo + j)).eval mask = 1 ∧
        M.logical (((env.bind v (env.eval lo + j)).bind g 0).target t) = some (Q j))
    (hband : ∀ j (b : Band), b = b₁ ∨ b = b₂ →
      ((env.bind v (env.eval lo + j)).bind g 0).eval b.lo = env.eval b.lo ∧
      ((env.bind v (env.eval lo + j)).bind g 0).eval b.hi = env.eval b.hi)
    (hcomm : ∀ i j, Commute (Q i) (Q j))
    (hprod : M.logical (env.target ts) =
      some (((List.range (env.eval hi - env.eval lo)).map Q).prod)) :
    runBody M call env (.forRange v lo hi (.forRange g (.lit 0) mask
        (.seq (.stmt (.condFrame [.bits .cRec b₁ 0] t))
        (.stmt (.condFrame [.bits .cRec b₂ 0] t))))) =
      runBody M call env (.seq (.stmt (.condFrame [.bits .cRec b₁ 0] ts))
        (.stmt (.condFrame [.bits .cRec b₂ 0] ts))) := by
  funext s
  rw [runBody_frames M call env b₁ b₂ ts _ hprod s]
  have hrecAt : ∀ j (b : Band), b = b₁ ∨ b = b₂ →
      ((env.bind v (env.eval lo + j)).bind g 0).recAt b.lo = env.recAt b.lo ∧
      ((env.bind v (env.eval lo + j)).bind g 0).recAt b.hi = env.recAt b.hi := fun j b hb ↦ by
    simp only [Env.recAt, (hband j b hb).1, (hband j b hb).2]
    exact ⟨rfl, rfl⟩
  set n := env.eval hi - env.eval lo
  show runIndices (fun j ↦ runBody M call (env.bind v (env.eval lo + j)) _) (List.range n) s = _
  rw [runIndices_conj _ Q (fun r ↦ parity r (env.recAt b₁.lo) (env.recAt b₁.hi))
    (fun r ↦ parity r (env.recAt b₂.lo) (env.recAt b₂.hi)) hcomm _ ?_ s]
  intro j hjm u
  have hj : j < n := List.mem_range.mp hjm
  · rcases hmask j hj with ⟨h0, hQ⟩ | ⟨h1, hP⟩
    · show runIndices _ (List.range ((env.bind v (env.eval lo + j)).eval mask -
          (env.bind v (env.eval lo + j)).eval (.lit 0))) u = _
      rw [h0, hQ]
      simp [runIndices, pureStep, powB, conj_one]
    · show runIndices _ (List.range ((env.bind v (env.eval lo + j)).eval mask -
          (env.bind v (env.eval lo + j)).eval (.lit 0))) u = _
      rw [h1]
      simp only [show (env.bind v (env.eval lo + j)).eval (.lit 0) = 0 from rfl,
        Nat.sub_zero, List.range_one]
      show follow (runBody M call ((env.bind v (env.eval lo + j)).bind g (0 + 0)) _ u) pureStep = _
      rw [Nat.add_zero, runBody_frames M call _ b₁ b₂ t _ hP u, (hrecAt j b₁ (.inl rfl)).1,
        (hrecAt j b₁ (.inl rfl)).2, (hrecAt j b₂ (.inr rfl)).1, (hrecAt j b₂ (.inr rfl)).2]
      simp [follow, collect, pureStep]

end FormalRV.Compile.Passes.QecSemantics

namespace FormalRV.Compile.Passes.FanOut

open Matrix Classical
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.LayoutM (cksum flatMap_checks_length)
open scoped Kronecker

/-! ## §1. The definitions -/

/-- `surgeryBlock` whose extraction names the parents `all` instead of the merge's target. -/
def surgeryBlockOver (target all : LTarget) (m : MergedBlock) (rounds : IdxExpr)
    (syndrome parent : Band) : Prog :=
  let inner : Prog :=
    .seq (.seq (.seq (.seq (.stmt (.mergeOp target (some m)))
      (.stmt (.extract rounds (some (extractionSite all m.mname syndrome parent)))))
      (.stmt (.decode rounds (some (.cSyn, syndrome)))))
      (.stmt (.decode rounds (some (.cRec, m.mout)))))
      (.stmt (.split (some { sblk := m.mname, yields := target })))
  .seq (.seq (.seq (.stmt (.alloc .phys m.manc)) (.stmt (.prepPlus m.manc)))
    (.stmt (.alloc .phys m.mcheckAnc))) inner

theorem surgeryBlockOver_self (target : LTarget) (m : MergedBlock) (rounds : IdxExpr)
    (syndrome parent : Band) :
    surgeryBlockOver target target m rounds syndrome parent =
      surgeryBlock target m rounds syndrome parent := rfl

/-- `fusedBlockM` whose second surgery extracts the parent list `all` (its syndrome band and
parent band sized by `width₂`); the merge target `anc :: ts`, the split and the frames are as in
`fusedBlockM`. -/
def fusedBlockFanM (π₁ π₂ : Protocol) (c : LFactor) (ts all : LTarget) (cur : Cursors)
    (blk : Nat) (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (w : Nat) : Prog :=
  let x : Band := ⟨cur.logical, .add cur.logical (.lit 1)⟩
  let c₁ := cur.fused₁
  let c₂ := cur.fused₂ π₁ reserve₁
  let c₃ := cur.fused₃M π₁ π₂ reserve₁ reserve₂
  let t₁ : LTarget := [c, ancillaFactor cur.logical .z]
  let t₂ : LTarget := ancillaFactor cur.logical .x :: ts
  .seq (.seq (.seq (.seq (.stmt (.alloc .logical x)) (.stmt (.prepState .plus x)))
    (.seq (surgeryBlock t₁ (c₁.merged π₁ t₁ blk) (.lit π₁.rounds) (c₁.syndrome width₁)
        (c₁.parent π₁ width₁))
      (surgeryBlockOver t₂ all (c₂.merged π₂ t₂ (blk + 1)) (.lit π₂.rounds) (c₂.syndrome width₂)
        (c₂.parent π₂ width₂))))
    (readoutBlock (ancillaFactor cur.logical .z) (c₃.readoutBand w)))
    (.seq (.seq (.stmt (.condFrame [.bits .cRec (c₂.selector π₂) 0] [c]))
      (.stmt (.condFrame [.bits .cRec (c₁.selector π₁) 0] ts)))
      (.stmt (.condFrame [.bits .cRec (c₃.readoutBand w) 0] ts)))

/-- With `all` the merge's own target, the block is `fusedBlockM`. -/
theorem fusedBlockFanM_self (π₁ π₂ : Protocol) (c : LFactor) (ts : LTarget) (cur : Cursors)
    (blk : Nat) (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (w : Nat) :
    fusedBlockFanM π₁ π₂ c ts (ancillaFactor cur.logical .x :: ts) cur blk width₁ reserve₁
      width₂ reserve₂ w =
      fusedBlockM π₁ π₂ c ts cur blk width₁ reserve₁ width₂ reserve₂ w := rfl


variable {d : Type*} [Fintype d] [DecidableEq d]

theorem stmt_extract_over (M : Model d) (env : Env) (target all : LTarget) (name : String)
    (rounds : IdxExpr) (syndrome parent : Band) (h R : Nat) (hrounds : env.eval rounds = R)
    (hsub : parentBlocks (env.target target) ⊆ parentBlocks (env.target all))
    (hsyn : env.eval syndrome.hi - env.eval syndrome.lo =
      R * ((parentBlocks (env.target all)).flatMap M.checks).length) :
    ImplementsOn (fun c ↦ c.seam = .merged name (env.target target) h)
      (stmt M env (.extract rounds (some (extractionSite all name syndrome parent))))
      (Kernel.schedule (extractSchedule ((parentBlocks (env.target all)).flatMap M.checks)
        (env.synAt syndrome.lo) (R *
        ((parentBlocks (env.target all)).flatMap M.checks).length))) := by
  intro s hs
  have hs' : s.seam = .merged name (env.target target) h := hs
  have hm := implements_measureSeq (extractSchedule ((parentBlocks (env.target all)).flatMap
    M.checks) (env.synAt syndrome.lo)
    (R * ((parentBlocks (env.target all)).flatMap M.checks).length)) s trivial
  simp only [stmt, extractionSite, hs', Env.extractParents_none, hsub, and_self, ite_true, hrounds,
    hsyn]
  exact hm

/-! ## §2. The template over `all` -/

/-- The kernel of `surgeryBlockOver`: `blockKernel` with the extraction over `all`. -/
noncomputable def blockKernelOver (M : Model d) (env : Env) (target all : LTarget)
    (m : MergedBlock) (P : Matrix d d ℂ) (R : Nat) (syndrome : Band) : Kernel d :=
  let h := env.physAt m.manc.lo
  let checks := (parentBlocks (env.target all)).flatMap M.checks
  ((((Kernel.relabel id).andThen (Layout.Kernel.prep h)).andThen (Kernel.relabel id)).andThen
    (((((Layout.Kernel.merge m.mname (env.target target) h
        (mergeSchedule P (env.recAt m.mout.lo) R)).andThen
      (Kernel.schedule (extractSchedule checks (env.synAt syndrome.lo)
        (R * checks.length)))).andThen
      (Kernel.relabel id)).andThen (Kernel.relabel id)).andThen Kernel.split))

theorem blockKernelOver_additive (M : Model d) (env : Env) (target all : LTarget)
    (m : MergedBlock) (P : Matrix d d ℂ) (R : Nat) (syndrome : Band) :
    (blockKernelOver M env target all m P R syndrome).Additive := by
  simp only [blockKernelOver]
  refine Kernel.andThen_additive (Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.relabel_additive _) (Layout.Kernel.prep_additive _)) (Kernel.relabel_additive _)) ?_
  exact Kernel.andThen_additive (Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.andThen_additive (Layout.Kernel.merge_additive _ _ _ _) (Kernel.schedule_additive _))
    (Kernel.relabel_additive _)) (Kernel.relabel_additive _)) Kernel.split_additive

/-- **The template over `all` is its kernel on idle branches** and releases the helper. -/
theorem block_implements_over (M : Model d) (env : Env) (call : CallAlgebra d)
    (target all : LTarget) (m : MergedBlock) (rounds : IdxExpr)
    (syndrome parent : Band) (P : Matrix d d ℂ) (hP : M.logical (env.target target) = some P)
    (R : Nat) (hRpos : 0 < R)
    (hout : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R)
    (hhelper : env.eval m.manc.hi = env.eval m.manc.lo + 1)
    (hrounds : env.eval rounds = R)
    (hsub : parentBlocks (env.target target) ⊆ parentBlocks (env.target all))
    (hsyn : env.eval syndrome.hi - env.eval syndrome.lo =
      R * ((parentBlocks (env.target all)).flatMap M.checks).length)
    (hfan : m.fan = none := by rfl) :
    ImplementsOn (fun c ↦ c.seam = .idle)
        (runBody M call env (surgeryBlockOver target all m rounds syndrome parent))
        (blockKernelOver M env target all m P R syndrome) ∧
      Carries (blockKernelOver M env target all m P R syndrome) (fun c ↦ c.seam = .idle)
        (fun c ↦ c.seam = .idle) := by
  set h := env.physAt m.manc.lo
  set tgt := env.target target
  let merged : Config → Prop := fun c ↦ c.seam = .merged m.mname tgt h
  have hpre : ImplementsOn (fun c ↦ c.seam = .idle)
      (runBody M call env (.seq (.seq (.stmt (.alloc .phys m.manc)) (.stmt (.prepPlus m.manc)))
        (.stmt (.alloc .phys m.mcheckAnc))))
      (((Kernel.relabel (d := d) id).andThen (Layout.Kernel.prep h)).andThen
        (Kernel.relabel id)) := by
    refine implementsOn_seq M env call (Q := fun c ↦ c.seam = .prepared h) ?_
      (implementsOn_stmt_pure M env call _ (stmt_alloc M env _ _) _) ?_
    · refine implementsOn_seq M env call (Q := fun c ↦ c.seam = .idle)
        (implementsOn_stmt_pure M env call _ (stmt_alloc M env _ _) _) ?_ (carries_relabel_id _)
      intro s hs
      rw [runBody_stmt, stmt_prepPlus M env m.manc s hs hhelper]; rfl
    · refine carries_andThen (carries_relabel_id _) ?_
      intro c _ p hp
      simp only [Layout.Kernel.prep, List.mem_singleton] at hp
      subst hp; rfl
  have hpreC : Carries (((Kernel.relabel (d := d) id).andThen (Layout.Kernel.prep h)).andThen
      (Kernel.relabel id))
      (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .prepared h) := by
    refine carries_andThen (carries_andThen (carries_relabel_id _) ?_) (carries_relabel_id _)
    intro c _ p hp
    simp only [Layout.Kernel.prep, List.mem_singleton] at hp
    subst hp; rfl
  have hmerge : ImplementsOn (fun c ↦ c.seam = .prepared h)
      (runBody M call env (.stmt (.mergeOp target (some m))))
      (Layout.Kernel.merge m.mname tgt h (mergeSchedule P (env.recAt m.mout.lo) R)) := by
    intro s hs
    rw [runBody_stmt, stmt_merge M env target m s P hP R hRpos hout hs hfan,
      implements_measureSeq _ _ trivial]
    simp only [Layout.Kernel.merge, Kernel.apply, Kernel.andThen, Kernel.relabel, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def, id]
    rfl
  have hmergeC : Carries (Layout.Kernel.merge m.mname tgt h
    (mergeSchedule P (env.recAt m.mout.lo) R)) (fun c ↦ c.seam = .prepared h) merged := by
    refine carries_andThen (Q := merged) ?_ (schedule_carries_seam _ _ (mergeSchedule_seam P _ R))
    intro c _ p hp
    simp only [Kernel.relabel, List.mem_singleton] at hp
    subst hp; rfl
  have hext := stmt_extract_over M env target all m.mname rounds syndrome parent h R hrounds
    hsub hsyn
  have hextC := schedule_carries_seam (d := d) (.merged m.mname tgt h) _
    (extractSchedule_seam ((parentBlocks (env.target all)).flatMap M.checks) (env.synAt syndrome.lo)
      (R * ((parentBlocks (env.target all)).flatMap M.checks).length))
  have hsplit := stmt_split M env target m.mname h
  have hsplitC : Carries (Kernel.split (d := d)) merged (fun c ↦ c.seam = .idle) := by
    intro c _ p hp
    simp only [Kernel.split, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  have hdec : ∀ (P' : Config → Prop) (x : Option (CReg × Band)),
      ImplementsOn P' (runBody M call env (.stmt (.decode rounds x))) (Kernel.relabel id) :=
    fun P' x ↦ (implementsOn_stmt_pure M env call _ (stmt_decode M env _ _) P')
  have hinner : ImplementsOn (fun c ↦ c.seam = .prepared h)
      (runBody M call env (.seq (.seq (.seq (.seq (.stmt (.mergeOp target (some m)))
        (.stmt (.extract rounds (some (extractionSite all m.mname syndrome parent)))))
        (.stmt (.decode rounds (some (.cSyn, syndrome)))))
        (.stmt (.decode rounds (some (.cRec, m.mout)))))
        (.stmt (.split (some { sblk := m.mname, yields := target })))))
      ((((Layout.Kernel.merge m.mname tgt h (mergeSchedule P (env.recAt m.mout.lo) R)).andThen
        (Kernel.schedule (extractSchedule ((parentBlocks (env.target all)).flatMap M.checks)
          (env.synAt syndrome.lo)
          (R * ((parentBlocks (env.target all)).flatMap M.checks).length)))).andThen
        (Kernel.relabel id)).andThen (Kernel.relabel id) |>.andThen Kernel.split) := by
    refine implementsOn_seq M env call (Q := merged) ?_
      ((fun s hs ↦ by rw [runBody_stmt]; exact hsplit s hs)) ?_
    · refine implementsOn_seq M env call (Q := merged) ?_ (hdec _ _) ?_
      · refine implementsOn_seq M env call (Q := merged) ?_ (hdec _ _) ?_
        · exact implementsOn_seq M env call (Q := merged) (hmerge)
            (fun s hs ↦ hext s hs) hmergeC
        · exact carries_andThen hmergeC hextC
      · exact carries_andThen (carries_andThen hmergeC hextC) (carries_relabel_id _)
    · exact carries_andThen (carries_andThen (carries_andThen hmergeC hextC)
        (carries_relabel_id _)) (carries_relabel_id _)
  constructor
  · have hall := implementsOn_seq M env call (hpre) hinner hpreC
    simpa only [surgeryBlockOver, blockKernelOver] using hall
  · simp only [blockKernelOver]
    exact carries_andThen hpreC (carries_andThen (carries_andThen (carries_andThen
      (carries_andThen hmergeC hextC) (carries_relabel_id _)) (carries_relabel_id _)) hsplitC)

/-- **The template over `all` measures `P̄`**: the kernel's two branches,
the syndrome band of every block of `all` cleared. -/
theorem blockKernelOver_mix (M : Model d) (env : Env) (hM : M.Laws)
    (target all : LTarget) (m : MergedBlock) (syndrome : Band)
    (P : Matrix d d ℂ) (hP : M.logical (env.target target) = some P) (R : Nat) (hRpos : 0 < R)
    (ρ : Matrix d d ℂ) (hcode : M.InCodespace (parentBlocks (env.target all)) ρ)
    (hcomm : ∀ S ∈ (parentBlocks (env.target all)).flatMap M.checks, S * P = P * S)
    (r y : Nat → Bool) (z : FormalRV.QParamPPM.CReg → Nat → Bool) :
    mix ((blockKernelOver M env target all m P R syndrome).apply ⟨ρ ⊗ₖ zeroState, r, y, .idle, z⟩) =
      mix [surgeryOutcome P ρ r y z (env.recAt m.mout.lo) (env.synAt syndrome.lo) R
          (R * ((parentBlocks (env.target all)).flatMap M.checks).length) false,
        surgeryOutcome P ρ r y z (env.recAt m.mout.lo) (env.synAt syndrome.lo) R
          (R * ((parentBlocks (env.target all)).flatMap M.checks).length) true] := by
  have hPh := hM.logical_hermitian _ P hP
  have hPi := hM.logical_involution _ P hP
  let c1 : Config := ⟨r, y, .merged m.mname (env.target target) (env.physAt m.manc.lo), z⟩
  have hdisc : discardAncilla (ρ ⊗ₖ zeroState) = ρ := by
    rw [discardAncilla_tensor, zeroState_trace, one_smul]
  have hpre : (((Kernel.relabel (d := d) id).andThen
    (Layout.Kernel.prep (env.physAt m.manc.lo))).andThen
      (Kernel.relabel id)).apply ⟨ρ ⊗ₖ zeroState, r, y, .idle, z⟩ =
      [⟨ρ ⊗ₖ plusState, r, y, .prepared (env.physAt m.manc.lo), z⟩] := by
    simp only [Kernel.apply_andThen]
    simp only [Kernel.apply, Kernel.relabel, Layout.Kernel.prep, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, id, Config.with, State.config, hdisc]
  have hmerge : (Layout.Kernel.merge m.mname (env.target target) (env.physAt m.manc.lo)
      (mergeSchedule P (env.recAt m.mout.lo) R)).apply
        ⟨ρ ⊗ₖ plusState, r, y, .prepared (env.physAt m.manc.lo), z⟩ =
      (Kernel.schedule (mergeSchedule P (env.recAt m.mout.lo) R)).apply
        (c1.with (ρ ⊗ₖ plusState)) := by
    simp only [Layout.Kernel.merge, Kernel.apply_andThen]
    simp only [Kernel.apply, Kernel.relabel, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, id]
    rfl
  have hid : ∀ L : List (State d), L.flatMap (Kernel.relabel id).apply = L := flatMap_relabel_id
  simp only [blockKernelOver, Kernel.apply_andThen, hpre, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hmerge, hid]
  have hmix1 := merge_phase P ρ hPh hPi c1 (env.recAt m.mout.lo) R hRpos
  rw [mix_flatMap_congr Kernel.split_additive
    (mix_flatMap_congr (Kernel.schedule_additive _) hmix1)]
  funext c'
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append]
  rw [mix_append]
  have hx0 := extract_phase_blocks M hM P ρ _ hcode hcomm (env.synAt syndrome.lo)
    R (mergeConfig c1 (env.recAt m.mout.lo) false R) false
  have hx1 := extract_phase_blocks M hM P ρ _ hcode hcomm (env.synAt syndrome.lo)
    R (mergeConfig c1 (env.recAt m.mout.lo) true R) true
  rw [congrFun (mix_flatMap_congr Kernel.split_additive hx0) c',
    congrFun (mix_flatMap_congr Kernel.split_additive hx1) c']
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [split_phase, split_phase]
  simp only [mix_cons, mix_nil, add_zero]
  rfl



/-! ## The printed fan surgery

The compiler prints the second surgery of a fan-out as the template on the fixed factor
`[X_x]`, its merge carrying the family (`MergedBlock.fan`), its extraction the family range
(`ExtractSite.efan := m.fan`), its split yielding the fixed factor. On an idle branch it is the
kernel of the template over `all` with the merged target `fixed ++ selected` (`blockKernelOver`):
the merge measures the selected product, the extraction covers the whole range. -/

/-- **The printed fan surgery is the template over `all`** on idle branches: `t₂` grounds to the
merged target (the fixed factors, then the selected members), `all` to the extracted blocks (the
fixed factors, then every member of the range). -/
theorem fanSurgery_implements (M : Model d) (env : Env) (call : CallAlgebra d)
    (fixed t₂ all : LTarget) (m : MergedBlock) (rounds : IdxExpr)
    (syndrome parent : Band) (P : Matrix d d ℂ) (hP : M.logical (env.target t₂) = some P)
    (R : Nat) (hRpos : 0 < R)
    (hout : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R)
    (hhelper : env.eval m.manc.hi = env.eval m.manc.lo + 1)
    (hrounds : env.eval rounds = R)
    (htgt : env.mergedTarget fixed m.fan = env.target t₂)
    (hps : env.extractParents fixed m.fan = env.target all)
    (hsub : parentBlocks (env.target t₂) ⊆ parentBlocks (env.target all))
    (hsyn : env.eval syndrome.hi - env.eval syndrome.lo =
      R * ((parentBlocks (env.target all)).flatMap M.checks).length) :
    ImplementsOn (fun c ↦ c.seam = .idle)
        (runBody M call env (fanSurgery fixed m rounds syndrome parent))
        (blockKernelOver M env t₂ all m P R syndrome) := by
  set h := env.physAt m.manc.lo
  set tgt := env.target t₂
  let merged : Config → Prop := fun c ↦ c.seam = .merged m.mname tgt h
  have hpre : ImplementsOn (fun c ↦ c.seam = .idle)
      (runBody M call env (.seq (.seq (.stmt (.alloc .phys m.manc)) (.stmt (.prepPlus m.manc)))
        (.stmt (.alloc .phys m.mcheckAnc))))
      (((Kernel.relabel (d := d) id).andThen (Layout.Kernel.prep h)).andThen
        (Kernel.relabel id)) := by
    refine implementsOn_seq M env call (Q := fun c ↦ c.seam = .prepared h) ?_
      (implementsOn_stmt_pure M env call _ (stmt_alloc M env _ _) _) ?_
    · refine implementsOn_seq M env call (Q := fun c ↦ c.seam = .idle)
        (implementsOn_stmt_pure M env call _ (stmt_alloc M env _ _) _) ?_ (carries_relabel_id _)
      intro s hs
      rw [runBody_stmt, stmt_prepPlus M env m.manc s hs hhelper]; rfl
    · refine carries_andThen (carries_relabel_id _) ?_
      intro c _ p hp
      simp only [Layout.Kernel.prep, List.mem_singleton] at hp
      subst hp; rfl
  have hpreC : Carries (((Kernel.relabel (d := d) id).andThen (Layout.Kernel.prep h)).andThen
      (Kernel.relabel id))
      (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .prepared h) := by
    refine carries_andThen (carries_andThen (carries_relabel_id _) ?_) (carries_relabel_id _)
    intro c _ p hp
    simp only [Layout.Kernel.prep, List.mem_singleton] at hp
    subst hp; rfl
  have hmerge : ImplementsOn (fun c ↦ c.seam = .prepared h)
      (runBody M call env (.stmt (.mergeOp fixed (some m))))
      (Layout.Kernel.merge m.mname tgt h (mergeSchedule P (env.recAt m.mout.lo) R)) := by
    intro s hs
    have hP' : M.logical (env.mergedTarget fixed m.fan) = some P := by rw [htgt]; exact hP
    have hw : (env.eval m.mout.hi - env.eval m.mout.lo) % 2 = 0 ∧
        0 < env.eval m.mout.hi - env.eval m.mout.lo := by rw [hout]; omega
    have hdiv : (env.eval m.mout.hi - env.eval m.mout.lo) / 2 = R := by rw [hout]; omega
    rw [runBody_stmt, stmt_mergeOp_seam M env fixed m s P hP' h hs rfl hw, hdiv, htgt,
      implements_measureSeq _ _ trivial]
    simp only [Layout.Kernel.merge, Kernel.apply, Kernel.andThen, Kernel.relabel, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def, id]
    rfl
  have hmergeC : Carries (Layout.Kernel.merge m.mname tgt h
    (mergeSchedule P (env.recAt m.mout.lo) R)) (fun c ↦ c.seam = .prepared h) merged := by
    refine carries_andThen (Q := merged) ?_ (schedule_carries_seam _ _ (mergeSchedule_seam P _ R))
    intro c _ p hp
    simp only [Kernel.relabel, List.mem_singleton] at hp
    subst hp; rfl
  have hext : ImplementsOn merged
      (runBody M call env (.stmt (.extract rounds (some { extractionSite fixed m.mname syndrome
        parent with efan := m.fan }))))
      (Kernel.schedule (extractSchedule ((parentBlocks (env.target all)).flatMap M.checks)
        (env.synAt syndrome.lo) (R *
        ((parentBlocks (env.target all)).flatMap M.checks).length))) := by
    intro s hs
    have hs' : s.seam = .merged m.mname tgt h := hs
    have hm := implements_measureSeq (extractSchedule ((parentBlocks (env.target all)).flatMap
      M.checks) (env.synAt syndrome.lo)
      (R * ((parentBlocks (env.target all)).flatMap M.checks).length)) s trivial
    rw [runBody_stmt]
    simp only [stmt, extractionSite, hs', hps, hsub, and_self, ite_true, hrounds, hsyn]
    exact hm
  have hextC := schedule_carries_seam (d := d) (.merged m.mname tgt h) _
    (extractSchedule_seam ((parentBlocks (env.target all)).flatMap M.checks) (env.synAt syndrome.lo)
      (R * ((parentBlocks (env.target all)).flatMap M.checks).length))
  have hprefix : env.target fixed <+: tgt := by
    rw [← htgt, Env.mergedTarget]; exact List.prefix_append _ _
  have hsplit : ImplementsOn merged
      (runBody M call env (.stmt (.split (some { sblk := m.mname, yields := fixed }))))
      Kernel.split := by
    intro s hs
    have hs' : s.seam = .merged m.mname tgt h := hs
    rw [runBody_stmt]
    simp only [stmt, hs', hprefix, and_self, ite_true]
    rfl
  have hsplitC : Carries (Kernel.split (d := d)) merged (fun c ↦ c.seam = .idle) := by
    intro c _ p hp
    simp only [Kernel.split, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  have hdec : ∀ (P' : Config → Prop) (x : Option (CReg × Band)),
      ImplementsOn P' (runBody M call env (.stmt (.decode rounds x))) (Kernel.relabel id) :=
    fun P' x ↦ implementsOn_stmt_pure M env call _ (stmt_decode M env _ _) P'
  have hinner : ImplementsOn (fun c ↦ c.seam = .prepared h)
      (runBody M call env (.seq (.seq (.seq (.seq (.stmt (.mergeOp fixed (some m)))
        (.stmt (.extract rounds (some { extractionSite fixed m.mname syndrome parent with
          efan := m.fan }))))
        (.stmt (.decode rounds (some (.cSyn, syndrome)))))
        (.stmt (.decode rounds (some (.cRec, m.mout)))))
        (.stmt (.split (some { sblk := m.mname, yields := fixed })))))
      ((((Layout.Kernel.merge m.mname tgt h (mergeSchedule P (env.recAt m.mout.lo) R)).andThen
        (Kernel.schedule (extractSchedule ((parentBlocks (env.target all)).flatMap M.checks)
          (env.synAt syndrome.lo)
          (R * ((parentBlocks (env.target all)).flatMap M.checks).length)))).andThen
        (Kernel.relabel id)).andThen (Kernel.relabel id) |>.andThen Kernel.split) := by
    refine implementsOn_seq M env call (Q := merged) ?_ hsplit ?_
    · refine implementsOn_seq M env call (Q := merged) ?_ (hdec _ _) ?_
      · refine implementsOn_seq M env call (Q := merged) ?_ (hdec _ _) ?_
        · exact implementsOn_seq M env call (Q := merged) hmerge hext hmergeC
        · exact carries_andThen hmergeC hextC
      · exact carries_andThen (carries_andThen hmergeC hextC) (carries_relabel_id _)
    · exact carries_andThen (carries_andThen (carries_andThen hmergeC hextC)
        (carries_relabel_id _)) (carries_relabel_id _)
  have hall := implementsOn_seq M env call hpre hinner hpreC
  simpa only [fanSurgery, blockKernelOver] using hall


/-! ## The printed fan block and the template it is linked to

`fanBlockM` and `fusedBlockFanM` have the same prefix, readout and first surgery. They differ in
the second surgery (`fanSurgery` against `surgeryBlockOver`) and in the frames (the printed loop
against two product frames, nested the other way). When the two surgeries are the same step and the
loop is the two product frames (`QecSemantics.runBody_fanFrames`), the blocks have the same
successful runs, so every simulation of one is a simulation of the other (`simKR_of_sameOk`). -/

theorem runBody_seq_fun (M : Model d) (call : CallAlgebra d) (env : Env) (a b : Prog) :
    runBody M call env (.seq a b) = fun s ↦
    follow (runBody M call env a s) (runBody M call env b) :=
  rfl

/-- **The link, generically**: the printed shape and the template's shape have the same successful
runs. -/
theorem runBody_fan_sameOk (M : Model d) (call : CallAlgebra d) (env : Env)
    (A S₁ S₂ S₂' RO : Prog) (cfc : Stmt) (LOOP F₁ F₃ : Prog)
    (hS₂ : runBody M call env S₂' = runBody M call env S₂)
    (hloop : runBody M call env LOOP = runBody M call env (.seq F₁ F₃)) :
    Conv.SameOk
      (runBody M call env (.seq (.seq (.seq A (.seq S₁ S₂')) RO) (.seq (.stmt cfc) LOOP)))
      (runBody M call env (.seq (.seq (.seq A (.seq S₁ S₂)) RO)
      (.seq (.seq (.stmt cfc) F₁) F₃))) := by
  have hpre : runBody M call env (.seq (.seq A (.seq S₁ S₂')) RO) =
      runBody M call env (.seq (.seq A (.seq S₁ S₂)) RO) := by
    simp only [runBody_seq_fun, hS₂]
  rw [runBody_seq_fun M call env (.seq (.seq A (.seq S₁ S₂')) RO), hpre,
    runBody_seq_fun M call env (.seq (.seq A (.seq S₁ S₂)) RO)]
  refine Conv.SameOk.follow (Conv.SameOk.refl _) ?_
  rw [runBody_seq_fun M call env (.stmt cfc) LOOP, hloop,
    runBody_seq_fun M call env (.seq (.stmt cfc) F₁), runBody_seq_fun M call env (.stmt cfc) F₁]
  exact (Conv.follow_assoc _ _ _).symm

/-- On a branch that is not idle both surgeries fail alike, at the helper's preparation. -/
theorem runBody_surgery_eq (M : Model d) (call : CallAlgebra d) (env : Env)
    (fixed t₂ all : LTarget) (m m' : MergedBlock) (hanc : m'.manc = m.manc) (rounds : IdxExpr)
    (syndrome parent : Band) (K : Kernel d)
    (h₁ : ImplementsOn (fun c ↦ c.seam = .idle)
      (runBody M call env (fanSurgery fixed m rounds syndrome parent)) K)
    (h₂ : ImplementsOn (fun c ↦ c.seam = .idle)
      (runBody M call env (surgeryBlockOver t₂ all m' rounds syndrome parent)) K) :
    runBody M call env (fanSurgery fixed m rounds syndrome parent) =
      runBody M call env (surgeryBlockOver t₂ all m' rounds syndrome parent) := by
  funext s
  by_cases hs : s.seam = .idle
  · rw [h₁ s hs, h₂ s hs]
  · have hprep : stmt M env (.prepPlus m.manc) s =
        .error (.protocol "prepare |+>: a surgery helper is already live") := by
      cases hc : s.seam with
      | idle => exact absurd hc hs
      | prepared _ => simp [stmt, hc]
      | merged _ _ _ => simp [stmt, hc]
    simp only [fanSurgery, surgeryBlockOver, runBody_seq, runBody_stmt, stmt_alloc, follow_pure,
      hanc, hprep]
    rfl


/-- **The printed fan block and `fusedBlockFanM` have the same successful runs**, when their second
surgeries are the same step (`runBody_surgery_eq`) and the frame loop is the two product frames
(`QecSemantics.runBody_fanFrames`). -/
theorem fanBlockM_sameOk (M : Model d) (call : CallAlgebra d) (env : Env) (π₁ π₂ : Protocol)
    (c : LFactor) (fan : Fan) (gname : String) (ts all : LTarget) (cur : Cursors) (blk : Nat)
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr) (w : Nat)
    (hS₂ : runBody M call env (fanSurgery [ancillaFactor cur.logical .x]
        { (cur.fused₂ π₁ reserve₁).merged π₂ [ancillaFactor cur.logical .x] (blk + 1) with
          fan := some fan } (.lit π₂.rounds) ((cur.fused₂ π₁ reserve₁).syndrome width₂)
        ((cur.fused₂ π₁ reserve₁).parent π₂ width₂)) =
      runBody M call env (surgeryBlockOver (ancillaFactor cur.logical .x :: ts) all
        ((cur.fused₂ π₁ reserve₁).merged π₂ (ancillaFactor cur.logical .x :: ts) (blk + 1))
        (.lit π₂.rounds) ((cur.fused₂ π₁ reserve₁).syndrome width₂)
        ((cur.fused₂ π₁ reserve₁).parent π₂ width₂)))
    (hloop : runBody M call env (.forRange fan.binder fan.lo fan.hi (.forRange gname (.lit 0)
        fan.mask (.seq (.stmt (.condFrame [.bits .cRec (cur.fused₁.selector π₁) 0] [fan.factor]))
          (.stmt (.condFrame [.bits .cRec ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) 0]
            [fan.factor]))))) =
      runBody M call env (.seq (.stmt (.condFrame [.bits .cRec (cur.fused₁.selector π₁) 0] ts))
        (.stmt (.condFrame [.bits .cRec ((cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) 0]
          ts)))) :
    Conv.SameOk (runBody M call env (fanBlockM π₁ π₂ c fan gname cur blk width₁ reserve₁ width₂
        reserve₂ w))
      (runBody M call env (fusedBlockFanM π₁ π₂ c ts all cur blk width₁ reserve₁ width₂
        reserve₂ w)) :=
  runBody_fan_sameOk M call env _ _ _ _ _ _ _ _ _ hS₂ hloop

end FormalRV.Compile.Passes.FanOut

namespace FormalRV.Compile.Passes.Layout

open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.AddressedPauliMatrix (Density)

variable {width lw : Nat}

/-- A simulation through `g` is one through any step with the same successful runs. -/
theorem simKR_of_sameOk {R R' : SState lw → TState width → Prop}
    {f : FormalRV.QParamPPM.Instrument.Step (Density lw)} {g g' : Step (Fin (2 ^ width))}
    {K : Kernel (Fin (2 ^ width))} (h : SimKR R R' f g K) (hs : Conv.SameOk g' g) :
    SimKR R R' f g' K :=
  ⟨⟨h.1.1, fun s hs' ↦ (hs s _).mpr (h.1.2.1 s hs'), h.1.2.2⟩, h.2⟩

end FormalRV.Compile.Passes.Layout
