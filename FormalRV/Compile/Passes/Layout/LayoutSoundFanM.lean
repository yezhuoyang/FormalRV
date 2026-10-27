import FormalRV.Compile.Passes.Layout.LayoutSoundFusedM
import FormalRV.Compile.Passes.Fuse.FusionL
import FormalRV.Compile.Passes.Fuse.FuseFan
import FormalRV.Compile.Passes.Locality
import FormalRV.Compile.Passes.ExtractBlocks
import FormalRV.Compile.Passes.Layout.LayoutConv

/-!
# L5 over a family table: the fan-out (`fuse-fanout`)

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.5. OCaml: `Lower_fuse.match_fan`,
`Lower_alloc.fan_block`.

The pass replaces the loop `for v in [lo, hi): if g: <ppmc's CX(c, t(v))>` (`fanV`) by one
lattice-surgery CNOT from `c` onto the product of the selected targets. Its second surgery merges
`X_x` with the selected targets but extracts the checks of every block of the family range
(the printed block sizes its syndrome band for `1 + (hi - lo)` parents). `fusedBlockFanM` is
`fusedBlockM` with that extraction (`surgeryBlockOver`, parents `all`); `stmt`'s extraction admits
it because the parents' blocks contain the merge's (`stmt_extract_over`).

* §1 the definitions; §2 the template over `all` (`block_implements_over`, `blockKernelOver_mix`:
  the extra blocks are in the codespace and their checks commute with the merged logical, so the
  extraction only clears its syndrome bits);
* the printed form: `fanSurgery` (the merge carrying the family, the extraction its range, the
  split the fixed factor) is the template over `all` on idle branches (`fanSurgery_implements`),
  and the printed frame loop is one product frame (`QecSemantics.runBody_fanFrames`) when the
  members' logicals commute and the selected product is represented by their product;
* §3 `simK_fusedCore_all` (the core of `simK_fusedCore`, the second surgery over `all`) and
  `simK_fan_all`: the block simulates the loop, for a mask that selects at least one trip. The
  locality law (`Model.Local.check_comm_logical`) gives the commutation of the extra checks
  (`comm_of_local`), and `Encoding.logical` on one-factor targets their codespace
  (`fix_of_members`).

Proved first against a local copy of the relaxed extraction rule, in
`compiler/_scratch/fanout-guard-20261007/lean/FanAll.lean` (`stmtX`, which this `stmt` now is).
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
  cases a₁ <;> cases a₂ <;> simp only [powB, Bool.false_eq_true, if_false, if_true,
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
        (.seq (.stmt (.condFrame [.bits .cRec b₁ 0] t)) (.stmt (.condFrame [.bits .cRec b₂ 0] t))))) =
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
        (env.synAt syndrome.lo) (R * ((parentBlocks (env.target all)).flatMap M.checks).length))) := by
  intro s hs
  have hs' : s.seam = .merged name (env.target target) h := hs
  have hm := implements_measureSeq (extractSchedule ((parentBlocks (env.target all)).flatMap
    M.checks) (env.synAt syndrome.lo)
    (R * ((parentBlocks (env.target all)).flatMap M.checks).length)) s trivial
  simp only [stmt, extractionSite, hs', Env.extractParents_none, hsub, and_self, if_true, hrounds,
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
      (Kernel.schedule (extractSchedule checks (env.synAt syndrome.lo) (R * checks.length)))).andThen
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
      (((Kernel.relabel (d := d) id).andThen (Layout.Kernel.prep h)).andThen (Kernel.relabel id)) := by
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
  have hmergeC : Carries (Layout.Kernel.merge m.mname tgt h (mergeSchedule P (env.recAt m.mout.lo) R))
      (fun c ↦ c.seam = .prepared h) merged := by
    refine carries_andThen (Q := merged) ?_ (schedule_carries_seam _ _ (mergeSchedule_seam P _ R))
    intro c _ p hp
    simp only [Kernel.relabel, List.mem_singleton] at hp
    subst hp; rfl
  have hext := stmt_extract_over M env target all m.mname rounds syndrome parent h R hrounds hsub hsyn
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
  have hpre : (((Kernel.relabel (d := d) id).andThen (Layout.Kernel.prep (env.physAt m.manc.lo))).andThen
      (Kernel.relabel id)).apply ⟨ρ ⊗ₖ zeroState, r, y, .idle, z⟩ =
      [⟨ρ ⊗ₖ plusState, r, y, .prepared (env.physAt m.manc.lo), z⟩] := by
    simp only [Kernel.apply_andThen]
    simp only [Kernel.apply, Kernel.relabel, Layout.Kernel.prep, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, id, Config.with, State.config, hdisc]
  have hmerge : (Layout.Kernel.merge m.mname (env.target target) (env.physAt m.manc.lo)
      (mergeSchedule P (env.recAt m.mout.lo) R)).apply
        ⟨ρ ⊗ₖ plusState, r, y, .prepared (env.physAt m.manc.lo), z⟩ =
      (Kernel.schedule (mergeSchedule P (env.recAt m.mout.lo) R)).apply (c1.with (ρ ⊗ₖ plusState)) := by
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
      (((Kernel.relabel (d := d) id).andThen (Layout.Kernel.prep h)).andThen (Kernel.relabel id)) := by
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
  have hmergeC : Carries (Layout.Kernel.merge m.mname tgt h (mergeSchedule P (env.recAt m.mout.lo) R))
      (fun c ↦ c.seam = .prepared h) merged := by
    refine carries_andThen (Q := merged) ?_ (schedule_carries_seam _ _ (mergeSchedule_seam P _ R))
    intro c _ p hp
    simp only [Kernel.relabel, List.mem_singleton] at hp
    subst hp; rfl
  have hext : ImplementsOn merged
      (runBody M call env (.stmt (.extract rounds (some { extractionSite fixed m.mname syndrome
        parent with efan := m.fan }))))
      (Kernel.schedule (extractSchedule ((parentBlocks (env.target all)).flatMap M.checks)
        (env.synAt syndrome.lo) (R * ((parentBlocks (env.target all)).flatMap M.checks).length))) := by
    intro s hs
    have hs' : s.seam = .merged m.mname tgt h := hs
    have hm := implements_measureSeq (extractSchedule ((parentBlocks (env.target all)).flatMap
      M.checks) (env.synAt syndrome.lo)
      (R * ((parentBlocks (env.target all)).flatMap M.checks).length)) s trivial
    rw [runBody_stmt]
    simp only [stmt, extractionSite, hs', hps, hsub, and_self, if_true, hrounds, hsyn]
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
    simp only [stmt, hs', hprefix, and_self, if_true]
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
    runBody M call env (.seq a b) = fun s ↦ follow (runBody M call env a s) (runBody M call env b) :=
  rfl

/-- **The link, generically**: the printed shape and the template's shape have the same successful
runs. -/
theorem runBody_fan_sameOk (M : Model d) (call : CallAlgebra d) (env : Env)
    (A S₁ S₂ S₂' RO : Prog) (cfc : Stmt) (LOOP F₁ F₃ : Prog)
    (hS₂ : runBody M call env S₂' = runBody M call env S₂)
    (hloop : runBody M call env LOOP = runBody M call env (.seq F₁ F₃)) :
    Conv.SameOk
      (runBody M call env (.seq (.seq (.seq A (.seq S₁ S₂')) RO) (.seq (.stmt cfc) LOOP)))
      (runBody M call env (.seq (.seq (.seq A (.seq S₁ S₂)) RO) (.seq (.seq (.stmt cfc) F₁) F₃))) := by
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
      (runBody M call env (fusedBlockFanM π₁ π₂ c ts all cur blk width₁ reserve₁ width₂ reserve₂ w)) :=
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

/-! ## §3. The fused fan-out block simulates the loop -/

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (VProg VLeaf Operand VContext vWordL vWordsL vLeafL PLayout
  PFam FusedGate phiF phiO phiL vevalBody VCallAlgebra)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.FanOut
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
  {dc lw k : Nat} {π π₁ π₂ : Protocol} {ck : String → Nat}

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width)))
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

theorem qok_surgeryOver {qcallOK : Env → String → List IdxExpr → Prop} {env : Env}
    {target all : LTarget} {m : MergedBlock} {rounds : IdxExpr} {syn par : Band}
    (h : QOK M qcallOK env (surgeryBlockOver target all m rounds syn par))
    (hfan : m.fan = none := by rfl) :
    ∃ P, M.logical (env.target target) = some P := by
  simp only [surgeryBlockOver, QOK] at h
  have h' := h.2.1.1.1.1
  simp only [StmtOK, Option.bind_some, hfan, Env.mergedTarget_none] at h'
  exact h'

/-- `block_mix` for the template over `all`, under the relaxed rule. The extra blocks are in the
code image (`hfix`) and their checks commute with the merged logical (`hcomm`). -/
theorem block_mix_over (hM : M.Laws)
    (hchecks : ∀ b, (M.checks b).length = ck b.1) (hR : 0 < π.rounds) (env : Env)
    (target all : LTarget) (cur : Cursors) (blk : Nat) (wd : IdxExpr)
    (hwidth : env.eval wd = π.rounds * cksum ck (parentBlocks (env.target all)))
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} (hP : M.logical (env.target target) = some P)
    {F : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} (hPV : P * E.V = E.V * F)
    (hsub : parentBlocks (env.target target) ⊆ parentBlocks (env.target all))
    (hfix : ∀ S ∈ (parentBlocks (env.target all)).flatMap M.checks, S * E.V = E.V)
    (hcomm : ∀ S ∈ (parentBlocks (env.target all)).flatMap M.checks, S * P = P * S) :
    (ImplementsOn (fun c ↦ c.seam = .idle)
        (runBody M qcall env (surgeryBlockOver target all (cur.merged π target blk)
          (.lit π.rounds) (cur.syndrome wd) (cur.parent π wd)))
        (blockKernelOver M env target all (cur.merged π target blk) P π.rounds (cur.syndrome wd)) ∧
      Carries (blockKernelOver M env target all (cur.merged π target blk) P π.rounds
        (cur.syndrome wd)) (fun c ↦ c.seam = .idle) (fun c ↦ c.seam = .idle)) ∧
    ∀ (ρ : Density lw) (r y : Nat → Bool) (z : FormalRV.QParamPPM.CReg → Nat → Bool),
      ∃ y' : Nat → Bool,
      mix ((blockKernelOver M env target all (cur.merged π target blk) P π.rounds
          (cur.syndrome wd)).apply ⟨encodeDensity E.V ρ ⊗ₖ zeroState, r, y, .idle, z⟩) =
        mix ([false, true].map fun b ↦
          (⟨encodeDensity E.V (projHalf F b * ρ * projHalf F b) ⊗ₖ zeroState,
            mergedRecords r (env.recAt cur.records) b π.rounds, y', .idle, z⟩ : TState width)) := by
  set m := cur.merged π target blk
  set R := π.rounds
  have hout : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R := by
    simp only [m, Cursors.merged, Cursors.outcome, Env.eval_add, Env.eval_lit]
    omega
  have hhelper : env.eval m.manc.hi = env.eval m.manc.lo + 1 := by
    simp only [m, Cursors.merged, Cursors.helper, Env.eval_add, Env.eval_lit]
  have hsyn : env.eval (cur.syndrome wd).hi - env.eval (cur.syndrome wd).lo =
      R * ((parentBlocks (env.target all)).flatMap M.checks).length := by
    rw [flatMap_checks_length hchecks]
    simp only [Cursors.syndrome, Env.eval_add, hwidth]
    omega
  have hbi := block_implements_over M env qcall target all m (.lit R) (cur.syndrome wd)
    (cur.parent π wd) P hP R hR hout hhelper (Env.eval_lit env R) hsub hsyn
  refine ⟨hbi, fun ρ r y z ↦ ?_⟩
  have hmix := blockKernelOver_mix M env hM target all m (cur.syndrome wd) P hP R hR
    (encodeDensity E.V ρ) (encoded_codespace E hM _ hfix _) hcomm r y z
  refine ⟨clearedSyndrome y (env.synAt (cur.syndrome wd).lo)
    (R * ((parentBlocks (env.target all)).flatMap M.checks).length), ?_⟩
  rw [hmix]
  simp only [surgeryOutcome, measure_encoded E (hM.logical_hermitian _ P hP) hPV, List.map_cons,
    List.map_nil]
  rfl

set_option maxHeartbeats 8000000 in
/-- **The lattice-surgery gate simulates a source leaf that is its gate on the view** (the
target side of A-Fused and A-FusedH).  The gate on `c t` runs into eight branches; `m` equal
parts of each pair with the source's `8 m` branches.  The source obligation `hsrc`: from a state
that cleans to the view of `R`, the leaf runs into `8 m` branches that, the carriers `ys` of its
ports killed, clean to `1/(8m) · G (view R) G†`, `G = Π₊(Z_c) + Π₋(Z_c) P_t`, and keep every
record cell but those of `recs`. -/
theorem simK_fusedCore_all (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env} (hA : Agrees fams vctx env)
    (Γ : LState) {c : LFactor} {ts all : LTarget} {w : Nat} (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (hts : ∀ f ∈ ts, f.lfam ∈ fams)
    (hfree : opsFree (.data c :: ts.map .data) = true)
    {yc : Fin lw} (hvc : vWordL N dc lw vctx (.data c) = some (c.lkind, yc.val)) (hcd : yc.val < dc)
    {tws : List Word} (hvts : vWordsL N dc lw vctx (ts.map .data) = some tws)
    (htws : Fusion.DataWords dc lw tws) (hyct : ∀ v ∈ tws, v.2 ≠ yc.val) (hkc : c.lkind = .z)
    (hBsq : product lw tws * product lw tws = 1) (hBh : (product lw tws)ᴴ = product lw tws)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : env.eval width₂ = π₂.rounds * cksum ck (parentBlocks (env.target all)))
    (hsub : parentBlocks (env.target (ancillaFactor Γ.cur.logical .x :: ts)) ⊆
      parentBlocks (env.target all))
    (hfixAll : ∀ S ∈ (parentBlocks (env.target all)).flatMap M.checks, S * E.V = E.V)
    (hloc : ∀ P, M.logical (env.target (ancillaFactor Γ.cur.logical .x :: ts)) = some P →
      ∀ S ∈ (parentBlocks (env.target all)).flatMap M.checks, S * P = P * S)
    (hw0 : 0 < w) (ports : List IdxExpr) (recs : List CSite)
    (hmir : ∀ x ∈ recs, x.reg ∉ Γ.mirror) (m : Nat) (hm : 0 < m) (v : VProg)
    (hsrc : ∀ (s : SState lw) (ω : Wiring lw lw) (Rx : Density lw), Fusion.DataFixed dc ω →
      ω.clean s.quantum = ω.view Rx →
      ∃ (ys : List (Fin lw)) (S : List (SState lw)),
        (∀ y ∈ ys, ∃ a ∈ ports, y.val = dc + env.eval a) ∧
        vevalBody (vLeafL N dc lw) vcall vctx v s = .ok S ∧ S.length = 8 * m ∧
        (∀ s' ∈ S, (ω.killSrcs ys).clean s'.quantum = (1 / (8 * m : ℂ)) •
          ((Fusion.eigP (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) +
              Fusion.eigM (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) * product lw tws) *
            (ω.killSrcs ys).view Rx *
            (Fusion.eigP (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) +
              Fusion.eigM (wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix) * product lw tws)ᴴ)) ∧
        (∀ s' ∈ S, ∀ reg i, (∀ x ∈ recs, ¬ (reg = x.reg ∧ i = env.eval x.idx)) →
          s'.records reg i = s.records reg i))
    (hq : QOK M qcallOK env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w ports recs)
      (vevalBody (vLeafL N dc lw) vcall vctx v)
      (runBody M qcall env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K := by
  /- §1. The premises. -/
  simp only [opsFree, Bool.and_eq_true] at hfree
  obtain ⟨⟨hcp, hcg⟩, hts_free⟩ := hfree
  /- §2. The data operators: `A = Z_c`, `B` the targets' product on the logical register. -/
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  have hA_prod : product lw [(c.lkind, yc.val)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  set B : Density lw := product lw tws with hBdef
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  have hAB : B * A = A * B :=
    (Fusion.offWire_product (fun v hv ↦ ⟨(htws v hv).2, hyct v hv⟩)
      (FormalRV.BQCode.Pauli.Z).toMatrix).symm
  set CX : Density lw := Fusion.eigP A + Fusion.eigM A * B with hCX
  have hport_c : ∀ y : Fin lw, dc ≤ y.val → yc ≠ y := fun y hy h ↦ by
    have := congrArg Fin.val h; omega
  have hoffA : ∀ y : Fin lw, dc ≤ y.val → OffWire lw y A :=
    fun y hy ↦ WireView.offWire_wireOp (hport_c y hy) _
  have hoffB : ∀ y : Fin lw, dc ≤ y.val → OffWire lw y B :=
    fun y hy ↦ Fusion.offWire_product_port htws hy
  /- §4. The target's statements and their representatives. -/
  obtain ⟨⟨⟨⟨-, hqP⟩, hq₁, hq₂⟩, hqR⟩, ⟨hqF₁, hqF₂⟩, hqF₃⟩ := hq
  obtain ⟨ch, hch⟩ := hqP
  obtain ⟨P₁, hP₁⟩ := qok_surgery hq₁
  obtain ⟨P₂, hP₂⟩ := qok_surgeryOver hq₂
  obtain ⟨Pz, hPz⟩ := qok_readout hqR
  obtain ⟨Pc, hPc⟩ := hqF₁
  obtain ⟨Pt, hPt⟩ := hqF₂
  obtain ⟨Pt', hPt'⟩ := hqF₃
  have hPtt : Pt = Pt' := by rw [hPt] at hPt'; exact Option.some.inj hPt'
  subst hPtt
  set b := env.frame.logical + env.eval Γ.cur.logical with hbdef
  have hch' : M.deliver (.state .plus) ("LogicalAncilla", b, b + 1) = some ch := by
    have h := hch
    simp only [Env.eval_add, Env.eval_lit, hA.lfam] at h
    rw [← Nat.add_assoc] at h
    exact h
  obtain ⟨hb, hadd, hact⟩ := E.deliverPlus b ch hch'
  set xw : Fin lw := ⟨ancWire dc k b 0, hb⟩ with hxw
  have hxdc : dc ≤ xw.val := by simp only [hxw, ancWire]; omega
  have hgc := groundWord_vdata (dc := dc) (lw := lw) (k := k) hA hc hcp hcg hvc
  have hgts := groundWords_vdata (dc := dc) (lw := lw) (k := k) hA hts hts_free hvts
  have hgts' : (ts.map env.ground).mapM (groundWord N dc lw k) = some tws := hgts
  have hgz : groundWord N dc lw k (env.ground (ancillaFactor Γ.cur.logical .z)) = some (.z, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .z hb
  have hgx : groundWord N dc lw k (env.ground (ancillaFactor Γ.cur.logical .x)) = some (.x, xw.val) :=
    groundWord_anc hA.lfam Γ.cur.logical .x hb
  obtain ⟨hPV₁, hfix₁⟩ := E.logical _ [(c.lkind, yc.val), (.z, xw.val)] P₁ (by simp [groundWords, Env.target, hgc, hgz]) hP₁
  obtain ⟨hPV₂, hfix₂⟩ := E.logical _ ((.x, xw.val) :: tws) P₂
    (by simp [groundWords, Env.target, hgx, hgts']) hP₂
  obtain ⟨hPzV, -⟩ := E.logical _ [(.z, xw.val)] Pz (by simp [groundWords, Env.target, hgz]) hPz
  obtain ⟨hPcV, -⟩ := E.logical _ [(c.lkind, yc.val)] Pc (by simp [groundWords, Env.target, hgc]) hPc
  obtain ⟨hPtV, -⟩ := E.logical _ tws Pt hgts hPt
  have hZx : product lw [(.z, xw.val)] = wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix :=
    Fusion.product_port .z xw
  have hXx : product lw [(.x, xw.val)] = wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix :=
    Fusion.product_port .x xw
  rw [Fusion.product_pair, hA_prod, hZx] at hPV₁
  rw [Fusion.product_cons, hXx, hoffB xw hxdc] at hPV₂
  rw [hZx] at hPzV
  rw [hA_prod] at hPcV
  /- §5. The target's kernel: the ancilla, two surgeries, the readout, three frames. -/
  have hwid : env.eval ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi -
      env.eval ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo = w := by
    simp only [Cursors.readoutBand, Env.eval_add, Env.eval_lit]; omega
  obtain ⟨hS₁, hmix₁⟩ := block_mix E qcall hM hchecks hR₁ env [c, ancillaFactor Γ.cur.logical .z]
    Γ.cur.fused₁ Γ.blk width₁ (hwidth₁ env) hP₁ hPV₁ hfix₁
  obtain ⟨hS₂, hmix₂⟩ := block_mix_over E qcall hM hchecks hR₂ env
    (ancillaFactor Γ.cur.logical .x :: ts) all (Γ.cur.fused₂ π₁ reserve₁) (Γ.blk + 1) width₂
    hwidth₂ hP₂ hPV₂ hsub hfixAll (hloc P₂ hP₂)
  have hRO := readout_implements qcall env (ancillaFactor Γ.cur.logical .z)
    ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) hPz (by rw [hwid]; exact hw0)
  rw [hwid] at hRO
  have hpreI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.seq
        (.stmt (.alloc .logical ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩))
        (.stmt (.prepState .plus ⟨Γ.cur.logical, .add Γ.cur.logical (.lit 1)⟩))))
      (Kernel.deliver ch) := by
    intro u hu
    rw [runBody_seq, runBody_stmt, stmt_alloc, follow_pure, runBody_stmt,
      stmt_prepState M env .plus _ hch u hu]
    rfl
  have hpreC : Carries (Kernel.deliver ch) (fun cf ↦ cf.seam = .idle)
      (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp; simp only [Kernel.deliver, List.mem_singleton] at hp; subst hp; exact hcf
  have hROC : Carries (Kernel.readout Pz
      (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w)
      (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) := by
    intro cf hcf p hp
    simp only [Kernel.readout, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> exact hcf
  set Kf := ((Kernel.branch env ((Γ.cur.fused₂ π₁ reserve₁).selector π₂) (Kernel.conjBy Pc)
      (Kernel.relabel id)).andThen
    (Kernel.branch env (Γ.cur.fused₁.selector π₁) (Kernel.conjBy Pt) (Kernel.relabel id))).andThen
    (Kernel.branch env ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) (Kernel.conjBy Pt)
      (Kernel.relabel id)) with hKf
  have hKfC : Carries Kf (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (branch_conj_carries env _ Pc) (branch_conj_carries env _ Pt))
      (branch_conj_carries env _ Pt)
  have hKfadd : Kf.Additive :=
    Kernel.andThen_additive (Kernel.andThen_additive
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _))
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _)))
      (Kernel.branch_additive env _ (Kernel.conjBy_additive _) (Kernel.relabel_additive _))
  have hKfI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (.seq (.seq
        (.stmt (.condFrame [.bits .cRec ((Γ.cur.fused₂ π₁ reserve₁).selector π₂) 0] [c]))
        (.stmt (.condFrame [.bits .cRec (Γ.cur.fused₁.selector π₁) 0] ts)))
        (.stmt (.condFrame [.bits .cRec ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) 0]
          ts)))) Kf :=
    implementsOn_seq M env qcall (implementsOn_seq M env qcall
      (condFrame_implements M qcall env _ [c] hPc) (condFrame_implements M qcall env _ ts hPt)
      (branch_conj_carries env _ Pc)) (condFrame_implements M qcall env _ ts hPt)
      (carries_andThen (branch_conj_carries env _ Pc) (branch_conj_carries env _ Pt))
  set K := (((Kernel.deliver ch).andThen
    ((blockKernel M env [c, ancillaFactor Γ.cur.logical .z]
      (Γ.cur.fused₁.merged π₁ [c, ancillaFactor Γ.cur.logical .z] Γ.blk) P₁ π₁.rounds
      (Γ.cur.fused₁.syndrome width₁)).andThen
    (blockKernelOver M env (ancillaFactor Γ.cur.logical .x :: ts) all
      ((Γ.cur.fused₂ π₁ reserve₁).merged π₂ (ancillaFactor Γ.cur.logical .x :: ts) (Γ.blk + 1)) P₂
      π₂.rounds ((Γ.cur.fused₂ π₁ reserve₁).syndrome width₂)))).andThen
    (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w)).andThen
    Kf with hK
  have hKC : Carries K (fun cf ↦ cf.seam = .idle) (fun cf ↦ cf.seam = .idle) :=
    carries_andThen (carries_andThen (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2)) hROC)
      hKfC
  have hKadd : K.Additive := Kernel.andThen_additive (Kernel.andThen_additive
    (Kernel.andThen_additive (Kernel.deliver_additive hadd) (Kernel.andThen_additive
      (blockKernel_additive M env _ _ _ _ _) (blockKernelOver_additive M env _ _ _ _ _ _)))
    (Kernel.readout_additive _ _ _)) hKfadd
  have hKI : ImplementsOn (fun cf ↦ cf.seam = .idle)
      (runBody M qcall env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁ width₂ reserve₂ w)) K :=
    implementsOn_seq M env qcall (implementsOn_seq M env qcall
      (implementsOn_seq M env qcall (hpreI) (implementsOn_seq M env qcall (hS₁.1) hS₂.1 hS₁.2) hpreC)
      (hRO) (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2))) (hKfI)
      (carries_andThen (carries_andThen hpreC (carries_andThen hS₁.2 hS₂.2)) hROC)
  refine ⟨K, ⟨hKadd, hKI, hKC⟩, fun s tt hr ↦ ?_⟩
  obtain ⟨ω, Rx, hPo, hqt, hsq⟩ := hr.quantum
  obtain ⟨tq, tr, ty, tse, tsrc⟩ := tt
  have hq' : tq = encodeDensity E.V Rx ⊗ₖ zeroState := hqt
  have hse : tse = .idle := hr.seam
  subst hq' hse
  /- §6. The source run: `8 m` branches, each `1/(8m) · G (view R) G†` on the view. -/
  obtain ⟨ys, S, hys, hS, hSlen, hSq, hSr⟩ :=
    hsrc s ω Rx hPo.data hsq
  set ω' := ω.killSrcs ys with hω'
  /- §7. The target run, as a mixture of eight branches. -/
  have hdel : (Kernel.deliver ch).apply
      (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width) =
      [⟨encodeDensity E.V (prepW lw (fun _ : Fin 1 ↦ xw) WireView.plusKet Rx) ⊗ₖ zeroState, tr,
        ty, .idle, tsrc⟩] := by
    simp only [Kernel.apply, Kernel.deliver, List.map_cons, List.map_nil, discardAncilla_tensor,
      zeroState_trace, one_smul, hact]
    rfl
  set R₀ := prepW lw (fun _ : Fin 1 ↦ xw) WireView.plusKet Rx with hR₀
  obtain ⟨y₁', hm₁⟩ := hmix₁ R₀ tr ty tsrc
  have h2 := fun a : Bool ↦ hmix₂
    (projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a * R₀ *
      projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a)
    (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a π₁.rounds) y₁' tsrc
  choose y₂' hm₂ using h2
  set G2 : Bool → List (TState width) := fun a ↦ [false, true].map fun β ↦
    (⟨encodeDensity E.V (projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β *
        (projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a * R₀ *
          projHalf (A * wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) a) *
        projHalf (B * wireOp lw xw (FormalRV.BQCode.Pauli.X).toMatrix) β) ⊗ₖ zeroState,
      mergedRecords (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a π₁.rounds)
        (env.recAt (Γ.cur.fused₂ π₁ reserve₁).records) β π₂.rounds, y₂' a, .idle, tsrc⟩ :
      TState width) with hG2
  have hchain := mix_bind_idx (blockKernelOver_additive M env _ _ _ _ _ _) [false, true] _ hm₁ G2
    (fun a _ ↦ hm₂ a)
  have hKapply : K.apply (⟨encodeDensity E.V Rx ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩ : TState width) =
      (((List.flatMap (blockKernelOver M env (ancillaFactor Γ.cur.logical .x :: ts) all
          ((Γ.cur.fused₂ π₁ reserve₁).merged π₂ (ancillaFactor Γ.cur.logical .x :: ts) (Γ.blk + 1)) P₂
          π₂.rounds ((Γ.cur.fused₂ π₁ reserve₁).syndrome width₂)).apply
        ((blockKernel M env [c, ancillaFactor Γ.cur.logical .z]
          (Γ.cur.fused₁.merged π₁ [c, ancillaFactor Γ.cur.logical .z] Γ.blk) P₁ π₁.rounds
          (Γ.cur.fused₁.syndrome width₁)).apply
            ⟨encodeDensity E.V R₀ ⊗ₖ zeroState, tr, ty, .idle, tsrc⟩)).flatMap
        (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
          w).apply)).flatMap Kf.apply := by
    rw [hK, Kernel.apply_andThen, Kernel.apply_andThen, Kernel.apply_andThen, hdel,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Kernel.apply_andThen]
  have hmixK := mix_flatMap_congr hKfadd (mix_flatMap_congr (Kernel.readout_additive Pz
    (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w) hchain)
  rw [← hKapply] at hmixK
  set T8 := (([false, true].flatMap G2).flatMap
    (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w).apply).flatMap
      Kf.apply with hT8
  /- §8. The wiring after the gate: the ports' carriers are dead. -/
  have hsrc_data : ∀ (v : Nat) (hv : v < lw), v < dc → ω'.src ⟨v, hv⟩ = some ⟨v, hv⟩ := by
    intro v hv hvd
    rw [hω', Wiring.killSrcs_src, hPo.data v hv hvd]
    simp only
    rw [if_neg]
    intro hm
    obtain ⟨a, -, hya⟩ := hys _ hm
    simp only at hya
    omega
  have hPo' : PortsOK dc k env (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w ports recs) ω' := by
    refine ⟨hPo.lfam, hsrc_data, ?_, ?_⟩
    · show PHolds env dc k ω' (fun _ ↦ False) (ports.map PEntry.mask ++ Γ.ports)
      refine pholds_prepend env dc k ω' Γ.ports _ _ (fun e he _ ↦ ?_) ?_
      · obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
        trivial
      · refine pholds_weaken env dc k ω' Γ.ports _ _ (fun i hi ↦ ?_)
          (pholds_frame env dc k ω ω' (fun i ↦ ∃ a ∈ ports, i = env.eval a)
            (fun e v he hS ↦ ?_) Γ.ports _ hPo.holds)
        · rcases hi with hF | ⟨a, ha, h⟩
          · exact hF.elim
          · exact Or.inr ⟨.mask a, List.mem_map.mpr ⟨a, ha, rfl⟩, h⟩
        · rw [hω', Wiring.killSrcs_src, he]
          simp only
          rw [if_neg]
          intro hm
          apply hS
          obtain ⟨a, ha, hya⟩ := hys _ hm
          exact ⟨a, ha, by omega⟩
    · show LiveBelow dc k ω'
        (env.frame.logical + env.eval (Γ.cur.fused₄M π₁ π₂ reserve₁ reserve₂ w).logical)
      have hlog : env.eval (Γ.cur.fused₄M π₁ π₂ reserve₁ reserve₂ w).logical =
          env.eval Γ.cur.logical + 1 := by
        simp only [Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁, Cursors.advance,
          Env.eval_add, Env.eval_lit]
      rw [hlog]
      refine LiveBelow.mono (c := b) (fun e he hs ↦ ?_) (by omega)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      exact hPo.below e he (by simp [(ω.killSrcs_src_some hv).2])
  /- §9. Each of the eight target branches. -/
  have hxdead : ω'.src xw = none := by
    have h0 : ω.src xw = none := by
      cases h : ω.src xw with
      | none => rfl
      | some v =>
          exfalso
          have := hPo.below xw hxdc (by simp [h])
          exact lt_irrefl _ this
    rw [hω', Wiring.killSrcs_src, h0]
  have hliftA : ω'.Lifts A A := ω'.lifts_wireOp (hsrc_data yc.val yc.isLt hcd) _
  have hliftB : ω'.Lifts B B := Fusion.DataFixed.lifts (dc := dc) hsrc_data htws
  have hliftCX : ω'.Lifts CX CX :=
    ω'.lifts_add (Fusion.lifts_eigP hliftA) (ω'.lifts_mul (Fusion.lifts_eigM hliftA) hliftB)
  have hK3_apply : ∀ (ρ : Density lw) (v : TState width),
      v.quantum = encodeDensity E.V ρ ⊗ₖ zeroState →
      (Kernel.readout Pz (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
        w).apply v =
        [false, true].map fun e ↦ ({ v.config with records := (readoutRecords v.records
          (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w e) } : Config).with
          (encoded E (projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e * ρ *
            projHalf (wireOp lw xw (FormalRV.BQCode.Pauli.Z).toMatrix) e)) := by
    intro ρ v hv
    rw [readout_apply, hv]
    simp only [readout_encoded E (hM.logical_hermitian _ Pz hPz) hPzV]
  have hKf_apply : ∀ (v : TState width) (ρ : Density lw), v.quantum = encoded E ρ →
      Kf.apply v = [v.config.with (encoded E (Fusion.frameIf B
        (parity v.records (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
          (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi))
        (Fusion.frameIf B (parity v.records (env.recAt (Γ.cur.fused₁.selector π₁).lo)
            (env.recAt (Γ.cur.fused₁.selector π₁).hi))
          (Fusion.frameIf A (parity v.records (env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).lo)
              (env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).hi)) ρ))))] := by
    intro v ρ hv
    rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, branch_conj_apply, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, branch_conj_apply]
    simp only [Config.with_config, Config.with_quantum, Config.with_records, State.config_records]
    rw [hv, frame_encoded E hPcV, frame_encoded E hPtV, frame_encoded E hPtV]
  have hO₂ : env.recAt (Γ.cur.fused₂ π₁ reserve₁).records =
      env.recAt Γ.cur.records + 2 * π₁.rounds := by
    simp only [Env.recAt, Cursors.fused₂, Cursors.fused₁, Cursors.advance, Env.eval_add,
      Env.eval_lit]
    omega
  have hO₃ : env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo =
      env.recAt Γ.cur.records + 2 * π₁.rounds + 2 * π₂.rounds := by
    simp only [Env.recAt, Cursors.readoutBand, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁,
      Cursors.advance, Env.eval_add, Env.eval_lit]
    omega
  have hO₃h : env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi =
      env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo + w := by
    simp only [Env.recAt, Cursors.readoutBand, Env.eval_add, Env.eval_lit]
    omega
  have hB₁ : env.recAt (Γ.cur.fused₁.selector π₁).lo = env.recAt Γ.cur.records + 2 * π₁.rounds - 2 ∧
      env.recAt (Γ.cur.fused₁.selector π₁).hi = env.recAt Γ.cur.records + 2 * π₁.rounds := by
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Cursors.fused₁, Env.eval_sub,
        Env.eval_add, Env.eval_lit] <;> omega
  have hB₂ : env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).lo =
        env.recAt (Γ.cur.fused₂ π₁ reserve₁).records + 2 * π₂.rounds - 2 ∧
      env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).hi =
        env.recAt (Γ.cur.fused₂ π₁ reserve₁).records + 2 * π₂.rounds := by
    constructor <;>
      simp only [Env.recAt, Cursors.selector, Cursors.outcome, Env.eval_sub, Env.eval_add,
        Env.eval_lit] <;> omega
  set r₃f : Bool → Bool → Bool → Nat → Bool := fun a β e ↦
    readoutRecords (mergedRecords (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a π₁.rounds)
      (env.recAt (Γ.cur.fused₂ π₁ reserve₁).records) β π₂.rounds)
      (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo) w e with hr₃f
  have hpar : ∀ a β e : Bool,
      parity (r₃f a β e) (env.recAt (Γ.cur.fused₁.selector π₁).lo)
          (env.recAt (Γ.cur.fused₁.selector π₁).hi) = a ∧
      parity (r₃f a β e) (env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).lo)
          (env.recAt ((Γ.cur.fused₂ π₁ reserve₁).selector π₂).hi) = β ∧
      parity (r₃f a β e) (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).lo)
          (env.recAt ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w).hi) = e := by
    intro a β e
    refine ⟨?_, ?_, ?_⟩
    · rw [hB₁.1, hB₁.2]
      refine (parity_congr (mergedRecords tr (env.recAt Γ.cur.records) a π₁.rounds) (r₃f a β e) _ _
        (fun j _ hj ↦ ?_)).trans (final_pair_parity tr _ a π₁.rounds hR₁)
      show readoutRecords (mergedRecords (mergedRecords tr _ a π₁.rounds) _ β π₂.rounds) _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega)]
      rfl
    · rw [hB₂.1, hB₂.2]
      refine (parity_congr (mergedRecords (mergedRecords tr (env.recAt Γ.cur.fused₁.records) a
        π₁.rounds) (env.recAt (Γ.cur.fused₂ π₁ reserve₁).records) β π₂.rounds) (r₃f a β e) _ _
        (fun j _ hj ↦ ?_)).trans (final_pair_parity _ _ β π₂.rounds hR₂)
      show readoutRecords _ _ w e j = _
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; rw [hO₂] at hj; omega)]
    · rw [hO₃h]
      exact readoutRecords_parity _ _ w e hw0
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hT8u : ∀ u ∈ T8, u.seam = .idle ∧ u.source = tsrc ∧
      (∀ j, j < env.recAt Γ.cur.records → u.records j = tr j) ∧
      ∃ Rf : Density lw, u.quantum = encoded E Rf ∧
        ω'.view ((1 / m : ℂ) • Rf) = (1 / (8 * m : ℂ)) • (CX * ω'.view Rx * CXᴴ) := by
    intro u hu
    rw [hT8] at hu
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨v₂, hv₂, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨a, -, hv₂⟩ := List.mem_flatMap.mp hv₂
    simp only [hG2] at hv₂
    obtain ⟨β, -, hv₂⟩ := List.mem_map.mp hv₂
    rw [hK3_apply _ v₂ (by rw [← hv₂])] at hv
    obtain ⟨e, -, hv⟩ := List.mem_map.mp hv
    rw [hKf_apply v _ (by rw [← hv]; rfl)] at hu
    rw [List.mem_singleton] at hu
    have hvrec : v.records = r₃f a β e := by rw [← hv, ← hv₂]; rfl
    have hvseam : v.seam = .idle := by rw [← hv, ← hv₂]; rfl
    have hvsrc : v.source = tsrc := by rw [← hv, ← hv₂]; rfl
    subst hu
    obtain ⟨hp₁, hp₂, hp₃⟩ := hpar a β e
    refine ⟨hvseam, hvsrc, fun j hj ↦ ?_, _, rfl, ?_⟩
    · show v.records j = tr j
      rw [hvrec, hr₃f]
      dsimp only
      rw [readoutRecords_below _ _ _ _ _ (by rw [hO₃]; omega),
        mergedRecords_below _ _ _ _ _ (by rw [hO₂]; omega),
        mergedRecords_below tr (env.recAt Γ.cur.fused₁.records) a π₁.rounds j hj]
    · rw [hvrec, hp₁, hp₂, hp₃, hR₀,
        gate_density hAsq hBsq hAB hAh hBh (hoffA xw hxdc) (hoffB xw hxdc) (fun _ ↦ xw) rfl a β e Rx,
        smul_smul, Wiring.view_smul, ω'.lifts_conj hliftCX (ω'.lifts_conjTranspose hliftCX),
        Fusion.ecol, ω'.view_dead_col hxdead]
      have hcoef : ((if e then (0 : ℂ) else 1) * star (if e then (0 : ℂ) else 1) +
          (if e then (1 : ℂ) else 0) * star (if e then (1 : ℂ) else 0)) = 1 := by
        cases e <;> simp
      rw [hcoef, one_smul, one_div_mul_one_div, mul_comm (m : ℂ) 8]
  have hT8len : T8.length = 8 := by
    have hKf1 : ∀ v : TState width, (Kf.apply v).length = 1 := by
      intro v
      rw [hKf, Kernel.apply_andThen, Kernel.apply_andThen, branch_conj_apply]
      simp [branch_conj_apply]
    simp [hT8, hKf1, readout_apply, hG2]
  /- §10. Pairing: `m` equal parts of each target branch, one per source branch. -/
  set T' := T8.flatMap fun u ↦ List.replicate m (u.config.with ((1 / m : ℂ) • u.quantum)) with hT'
  have hT'len : T'.length = 8 * m := by
    rw [hT', List.length_flatMap]
    simp only [List.length_replicate, List.map_const', List.sum_replicate, hT8len, smul_eq_mul]
  /- §11. The relation, branch by branch. -/
  refine ⟨S, hS, fun u hu ↦ ?_, T', hmixK.trans (mix_split m hm T8).symm,
    forall₂_of_all (by rw [hSlen, hT'len]) fun s' hs' u' hu' ↦ ?_⟩
  · simp only [Kernel.apply, List.mem_map] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    exact hKC _ rfl p hp
  obtain ⟨u, hu, hu'⟩ := List.mem_flatMap.mp hu'
  have hu'eq := List.eq_of_mem_replicate hu'
  subst hu'eq
  obtain ⟨hseam, hsrcu, hrecs, Rf, hRfq, hview⟩ := hT8u u hu
  refine ⟨⟨ω', (1 / m : ℂ) • Rf, hPo', ?_, ?_⟩, hseam, ?_, ?_, ?_⟩
  · show (1 / m : ℂ) • u.quantum = encoded E ((1 / m : ℂ) • Rf)
    rw [hRfq, encoded_smul]
  · rw [hSq s' hs', hview]
  · show Holds env s'.records u.records (fun _ _ ↦ False) (recs.map Entry.barrier ++ Γ.recs)
    refine holds_barriers env _ _ Γ.recs recs _
      (fun reg i ↦ ∃ x ∈ recs, reg = x.reg ∧ i = env.eval x.idx)
      (fun reg i hri ↦ Or.inr (by obtain ⟨x, hx, rfl, rfl⟩ := hri; exact ⟨x, hx, rfl, env, rfl⟩))
      ?_
    exact holds_frame env (env.recAt Γ.cur.records) s.records s'.records tr u.records hrecs
      Γ.recs _ (fun reg i hn ↦ hSr s' hs' reg i (fun x hx h ↦ hn ⟨x, hx, h.1, h.2⟩)) hr.fresh
      (holds_weaken _ _ _ _ _ _ (fun _ _ h ↦ h.elim) hr.holds)
  · show Fresh env (env.recAt (Γ.cur.fused₄M π₁ π₂ reserve₁ reserve₂ w).records)
      (recs.map Entry.barrier ++ Γ.recs)
    exact fresh_barriers env _ Γ.recs _ (fresh_mono env (by
      simp only [Env.recAt, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂, Cursors.fused₁,
        Cursors.advance, Env.eval_add, Env.eval_lit]; omega) Γ.recs hr.fresh)
  · intro r hrm
    show u.source r = s'.records r
    rw [hsrcu]
    refine (hr.mirror r hrm).trans ?_
    funext i
    exact (hSr s' hs' r i (fun x hx h ↦ hmir x hx (by rw [← h.1]; exact hrm))).symm

/-! ### The loop, its trips and the block's operands (from scratch `LayoutSoundFanM.lean`) -/

/-! ## The loop, its trips and the block's operands -/

/-- A factor at a context, its block and logical index as literals. -/
def litFactor (ctx : VContext) (f : LFactor) : LFactor :=
  { f with patch := .lit (ctx.eval f.patch), logical := .lit (ctx.eval f.logical) }

/-- The targets of the selected trips, in trip order. -/
def fanTargets (vctx : VContext) (v : String) (lo hi : IdxExpr) (g : GPred) (t : LFactor) :
    LTarget :=
  (fanTrips vctx v lo hi g).map fun i ↦ litFactor (tripCtx vctx v lo i) t

/-- The ports of the selected trips' patterns. -/
def fanPorts (vctx : VContext) (v : String) (lo hi : IdxExpr) (g : GPred) (ports : List IdxExpr) :
    List IdxExpr :=
  (fanTrips vctx v lo hi g).flatMap fun i ↦
    ports.map fun a ↦ IdxExpr.lit ((tripCtx vctx v lo i).eval a)

/-- The record cells of the selected trips' patterns. -/
def fanRecs (vctx : VContext) (v : String) (lo hi : IdxExpr) (g : GPred) (recs : List CSite) :
    List CSite :=
  (fanTrips vctx v lo hi g).flatMap fun i ↦
    recs.map fun r ↦ ({ r with idx := IdxExpr.lit ((tripCtx vctx v lo i).eval r.idx) } : CSite)

theorem vWordL_lit (vctx ctx : VContext) (f : LFactor) :
    vWordL N dc lw vctx (.data (litFactor ctx f)) = vWordL N dc lw ctx (.data f) := rfl

theorem opsFree_lit (ctx : Nat → VContext) (t : LFactor) :
    ∀ l : List Nat, opsFree ((l.map fun i ↦ litFactor (ctx i) t).map Operand.data) = true
  | [] => rfl
  | i :: l => by
      have ih := opsFree_lit ctx t l
      simp only [List.map_cons, opsFree, Bool.and_eq_true]
      exact ⟨⟨rfl, rfl⟩, ih⟩

theorem vWordsL_lit (vctx : VContext) (ctx : Nat → VContext) (t : LFactor) (wire : Nat → Nat) :
    ∀ l : List Nat, (∀ i ∈ l, vWordL N dc lw (ctx i) (.data t) = some (t.lkind, wire i)) →
      vWordsL N dc lw vctx ((l.map fun i ↦ litFactor (ctx i) t).map Operand.data) =
        some (l.map fun i ↦ (t.lkind, wire i))
  | [], _ => rfl
  | i :: l, h => by
      have ih := vWordsL_lit vctx ctx t wire l (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
      have h0 := h i (List.mem_cons_self ..)
      simp only [vWordsL] at ih ⊢
      simp only [List.map_cons, List.mapM_cons, vWordL_lit, h0, ih]
      rfl

/-- The targets of every trip of the range, selected or not: the blocks the printed extraction
covers. -/
def fanAllTargets (vctx : VContext) (v : String) (lo hi : IdxExpr) (t : LFactor) : LTarget :=
  (List.range (vctx.eval hi - vctx.eval lo)).map fun i ↦ litFactor (tripCtx vctx v lo i) t

theorem parentBlocks_target_subset (env : Env) {l₁ l₂ : LTarget} (h : l₁ ⊆ l₂) :
    parentBlocks (env.target l₁) ⊆ parentBlocks (env.target l₂) := by
  intro b hb
  simp only [parentBlocks, List.mem_eraseDups, Env.target, List.map_map] at hb ⊢
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  exact List.mem_map.mpr ⟨f, h hf, rfl⟩

/-- **`hloc` from locality**: a check of a block of `all` commutes with the logical of `t`, whose
blocks are among `all`'s: inside `t` by the stabilizer laws, outside by `Model.Local`. -/
theorem comm_of_local (hM : M.Laws) (L : M.Local) {t all : List GroundFactor}
    {P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ} (hP : M.logical t = some P)
    (hsub : parentBlocks t ⊆ parentBlocks all) (hvalid : ∀ a ∈ parentBlocks all, a ∈ L.valid) :
    ∀ S ∈ (parentBlocks all).flatMap M.checks, S * P = P * S := by
  intro S hS
  obtain ⟨b, hb, hSb⟩ := List.mem_flatMap.mp hS
  by_cases hbt : b ∈ parentBlocks t
  · exact hM.check_commutes t P hP S (List.mem_flatMap.mpr ⟨b, hbt, hSb⟩)
  · exact L.check_comm_logical hSb hP hbt (hvalid b hb) (fun a ha ↦ hvalid a (hsub ha))

/-- **`hfixAll` from the encoding**: the checks of every block of `all` fix the code image, when
each member is on a wire of the layout and its logical is represented (`Encoding.logical` on the
one-factor target). -/
theorem fix_of_members (all : List GroundFactor)
    (hmem : ∀ f ∈ all, (∃ w, groundWord N dc lw k f = some w) ∧
      ∃ P, M.logical [f] = some P) :
    ∀ S ∈ (parentBlocks all).flatMap M.checks, S * E.V = E.V := by
  intro S hS
  obtain ⟨b, hb, hSb⟩ := List.mem_flatMap.mp hS
  rw [parentBlocks, List.mem_eraseDups] at hb
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  obtain ⟨⟨w, hw⟩, P, hP⟩ := hmem f hf
  exact (E.logical [f] [w] P (by simp [groundWords, hw]) hP).2 S
    (by simp [parentBlocks, List.eraseDups_cons, hSb])

/-- The selected targets' blocks are among the range's. -/
theorem fan_sub (vctx : VContext) (env : Env) (x : IdxExpr) (v : String) (lo hi : IdxExpr)
    (g : GPred) (t : LFactor) :
    parentBlocks (env.target (ancillaFactor x .x :: fanTargets vctx v lo hi g t)) ⊆
      parentBlocks (env.target (ancillaFactor x .x :: fanAllTargets vctx v lo hi t)) :=
  parentBlocks_target_subset env (List.cons_subset_cons _
    (List.map_subset _ fun _ hx ↦ (List.mem_filter.mp hx).1))


set_option maxHeartbeats 4000000 in
/-- **A-Fan is sound**: the lattice-surgery CNOT from `c` onto the product of the selected targets
simulates the loop of ppmc's `CX(c, t(v))` it replaces, for a mask that selects at least one trip.
The loop's `3k` injections run into `64^k` branches, each `64⁻ᵏ · G (view R) G†` with
`G = Π₊(Z_c) + Π₋(Z_c) ∏ X_t` (`Fusion.fan_revProd`); the block's eight outcome branches are
corrected to the same `G` by its frames (`simK_fusedCore`).

The hypotheses: the control is a `Z` factor whose index does not move with the trip (`hcv`), the
target an `X` factor; each selected trip's two records per injection are apart (`hdist`); the
loop's source obligations hold (`hok`: at every selected trip the control and the target are on
different wires, and the ports fit); the block's printed-program obligations hold (`hq`). -/
theorem simK_fan_all (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env}
    (hA : Agrees fams vctx env) (Γ : LState) {v : String} {lo hi : IdxExpr} {g : GPred}
    {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat}
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hfree : opsFree [.data c] = true)
    (hkind : c.lkind = .z ∧ t.lkind = .x)
    (hsel : fanTrips vctx v lo hi g ≠ [])
    (hcv : ∀ i, (tripCtx vctx v lo i).eval c.patch = vctx.eval c.patch ∧
      (tripCtx vctx v lo i).eval c.logical = vctx.eval c.logical)
    (hdist : ∀ i ∈ fanTrips vctx v lo hi g,
      ¬ (r₁.reg = r₀.reg ∧
          (tripCtx vctx v lo i).eval r₁.idx = (tripCtx vctx v lo i).eval r₀.idx) ∧
      ¬ (r₃.reg = r₂.reg ∧
          (tripCtx vctx v lo i).eval r₃.idx = (tripCtx vctx v lo i).eval r₂.idx) ∧
      ¬ (r₅.reg = r₄.reg ∧
          (tripCtx vctx v lo i).eval r₅.idx = (tripCtx vctx v lo i).eval r₄.idx))
    (hwidth₁ : ∀ env : Env, env.eval width₁ =
      π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : env.eval width₂ =
      π₂.rounds * cksum ck (parentBlocks
        (env.target (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t))))
    (L : M.Local)
    (hvalid : ∀ a ∈ parentBlocks (env.target (ancillaFactor Γ.cur.logical .x ::
      fanAllTargets vctx v lo hi t)), a ∈ L.valid)
    (hmem : ∀ f ∈ env.target (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t),
      (∃ w, groundWord N dc lw k f = some w) ∧ ∃ P, M.logical [f] = some P)
    (hw0 : 0 < w)
    (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK N dc lw callOK vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
    (hq : QOK M qcallOK env (fusedBlockFanM π₁ π₂ c (fanTargets vctx v lo hi g t)
      (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t) Γ.cur Γ.blk
      width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ
      (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (fanPorts vctx v lo hi g [a₀, a₁, a₂])
        (fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅]))
      (vevalBody (vLeafL N dc lw) vcall vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
      (runBody M qcall env (fusedBlockFanM π₁ π₂ c (fanTargets vctx v lo hi g t)
        (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t) Γ.cur Γ.blk
        width₁ reserve₁ width₂ reserve₂ w)) K := by
  have hfixAll := fix_of_members E _ hmem
  have hloc : ∀ P, M.logical (env.target (ancillaFactor Γ.cur.logical .x ::
      fanTargets vctx v lo hi g t)) = some P →
      ∀ S ∈ (parentBlocks (env.target (ancillaFactor Γ.cur.logical .x ::
        fanAllTargets vctx v lo hi t))).flatMap M.checks, S * P = P * S :=
    fun P hP ↦ comm_of_local hM L hP (fan_sub vctx env Γ.cur.logical v lo hi g t) hvalid
  obtain ⟨hkc, hkt⟩ := hkind
  /- §1. The trips. -/
  set ctx : Nat → VContext := tripCtx vctx v lo with hctx
  set trips : List Nat := fanTrips vctx v lo hi g with htrips
  have htrip : ∀ i ∈ trips, i < vctx.eval hi - vctx.eval lo ∧
      g.eval (ctx i).scope (ctx i).aenv = true := fun i hi' ↦ by
    have h := List.mem_filter.mp hi'
    exact ⟨List.mem_range.mp h.1, h.2⟩
  have hok' : ∀ i, i < vctx.eval hi - vctx.eval lo → LeavesOK N dc lw callOK (ctx i)
      (.ite g (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) .skip) := hok
  have hokT : ∀ i ∈ trips, LeavesOK N dc lw callOK (ctx i)
      (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) := fun i hi' ↦ by
    obtain ⟨hlt, hg⟩ := htrip i hi'
    have h : (if g.eval (ctx i).scope (ctx i).aenv then
        LeavesOK N dc lw callOK (ctx i) (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
        else LeavesOK N dc lw callOK (ctx i) .skip) := hok' i hlt
    rw [if_pos hg] at h
    exact h
  /- §2. The control: one wire at every trip. -/
  have hcw : ∀ i, dataWire N (ctx i) c = dataWire N vctx c := fun i ↦ by
    simp only [dataWire, (hcv i).1, (hcv i).2]
  have hcword : ∀ i, vWordL N dc lw (ctx i) (.data c) = vWordL N dc lw vctx (.data c) := fun i ↦ by
    simp only [vWordL, (hcv i).1, (hcv i).2]
  have hfacts : ∀ i ∈ trips,
      vWordL N dc lw vctx (.data c) = some (c.lkind, dataWire N vctx c) ∧
      dataWire N vctx c < lw ∧ dataWire N vctx c < dc ∧
      vWordL N dc lw (ctx i) (.data t) = some (t.lkind, dataWire N (ctx i) t) ∧
      dataWire N (ctx i) t < lw ∧ dataWire N (ctx i) t < dc ∧
      dataWire N vctx c ≠ dataWire N (ctx i) t ∧
      dc + (ctx i).eval a₀ + 1 ≤ lw ∧ dc + (ctx i).eval a₁ + 1 ≤ lw ∧
      dc + (ctx i).eval a₂ + 1 ≤ lw := fun i hi' ↦ by
    obtain ⟨⟨wc, wt, hwords, hne⟩, h₀, h₁, h₂⟩ := hokT i hi'
    obtain ⟨hvc, hvt⟩ := vWords_pair hwords
    obtain ⟨hwc, hcl, hcd⟩ := vWord_data hvc
    obtain ⟨hwt, htl, htd⟩ := vWord_data hvt
    subst hwc hwt
    rw [hcw i] at hcl hcd hne
    rw [hcword i, hcw i] at hvc
    exact ⟨hvc, hcl, hcd, hvt, htl, htd, hne, h₀, h₁, h₂⟩
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ hsel
  obtain ⟨hvc, hcl, hcd, -⟩ := hfacts i₀ hi₀
  set yc : Fin lw := ⟨dataWire N vctx c, hcl⟩ with hyc
  set A : Density lw := wireOp lw yc (FormalRV.BQCode.Pauli.Z).toMatrix with hAdef
  have hA_prod : product lw [(c.lkind, dataWire N vctx c)] = A := by
    rw [hkc]; exact Fusion.product_port .z yc
  have hAsq : A * A = 1 := Fusion.wireOp_pauliZ_sq yc
  have hAh : Aᴴ = A := Fusion.wireOp_pauliZ_herm yc
  /- §3. The targets: `X` on a data wire off the control's, one per trip. -/
  set tw : Nat → Word := fun i ↦ (t.lkind, dataWire N (ctx i) t) with htw
  set Bw : Nat → Density lw := fun i ↦ product lw [tw i] with hBw
  set tws : List Word := trips.map tw with htws
  have hX : ∀ i ∈ trips, ∃ y : Fin lw, y.val = dataWire N (ctx i) t ∧ y ≠ yc ∧
      Bw i = wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix := fun i hi' ↦ by
    obtain ⟨-, -, -, -, htl, -, hne, -⟩ := hfacts i hi'
    refine ⟨⟨dataWire N (ctx i) t, htl⟩, rfl, fun h ↦ hne (congrArg Fin.val h).symm, ?_⟩
    show product lw [(t.lkind, dataWire N (ctx i) t)] = _
    rw [hkt]
    exact Fusion.product_port .x ⟨dataWire N (ctx i) t, htl⟩
  have hBA : ∀ i ∈ trips, Bw i * A = A * Bw i := fun i hi' ↦ by
    obtain ⟨y, -, hy, hB⟩ := hX i hi'
    rw [hB]
    exact WireView.wireOp_comm hy _ _
  have hBsq1 : ∀ i ∈ trips, Bw i * Bw i = 1 := fun i hi' ↦ by
    obtain ⟨y, -, -, hB⟩ := hX i hi'
    rw [hB]
    exact Fusion.wireOp_pauliX_sq y
  have hBh1 : ∀ i ∈ trips, (Bw i)ᴴ = Bw i := fun i hi' ↦ by
    obtain ⟨y, -, -, hB⟩ := hX i hi'
    rw [hB]
    exact Fusion.wireOp_pauliX_herm y
  have hBB : ∀ i ∈ trips, ∀ j ∈ trips, Bw i * Bw j = Bw j * Bw i := fun i hi' j hj' ↦ by
    obtain ⟨y, -, -, hB⟩ := hX i hi'
    obtain ⟨y', -, -, hB'⟩ := hX j hj'
    rw [hB, hB']
    by_cases h : y = y'
    · rw [h]
    · exact WireView.wireOp_comm h _ _
  have hprod : product lw tws = (trips.map Bw).prod := by
    rw [Fusion.product_map, htws, List.map_map]
    rfl
  have hmem : ∀ {P : Density lw → Prop}, (∀ i ∈ trips, P (Bw i)) → ∀ a ∈ trips.map Bw, P a :=
    fun h a ha ↦ by
      obtain ⟨i, hi', rfl⟩ := List.mem_map.mp ha
      exact h i hi'
  have hcomm : ∀ a ∈ trips.map Bw, ∀ b ∈ trips.map Bw, a * b = b * a := fun a ha b hb ↦ by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hb
    exact hBB i hi' j hj'
  have hBsq : product lw tws * product lw tws = 1 := by
    rw [hprod]
    exact Fusion.prod_sq_of_commute _ (hmem hBsq1) hcomm
  have hBh : (product lw tws)ᴴ = product lw tws := by
    rw [hprod]
    exact Fusion.prod_conjTranspose_of_commute _ (hmem hBh1) hcomm
  have hdw : Fusion.DataWords dc lw tws := fun x hx ↦ by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, -, -, -, htl, htd, -⟩ := hfacts i hi'
    exact ⟨htd, htl⟩
  have hyct : ∀ x ∈ tws, x.2 ≠ yc.val := fun x hx ↦ by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, -, -, -, -, -, hne, -⟩ := hfacts i hi'
    exact fun h ↦ hne h.symm
  have hvts : vWordsL N dc lw vctx ((fanTargets vctx v lo hi g t).map Operand.data) = some tws :=
    vWordsL_lit vctx ctx t (fun i ↦ dataWire N (ctx i) t) trips
      (fun i hi' ↦ (hfacts i hi').2.2.2.1)
  have hts : ∀ f ∈ fanTargets vctx v lo hi g t, f.lfam ∈ fams := fun f hf ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
    exact ht
  have hfree' : opsFree (.data c :: (fanTargets vctx v lo hi g t).map Operand.data) = true := by
    simp only [opsFree, Bool.and_eq_true, Bool.and_true] at hfree ⊢
    exact ⟨hfree, opsFree_lit ctx t trips⟩
  have hmir' : ∀ x ∈ fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅], x.reg ∉ Γ.mirror := by
    intro x hx hm
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := List.all_eq_true.mp hmir r hr
    simp [hm] at this
  /- §4. Each selected trip is the `CX` pattern's steps, in the trip's context. -/
  set steps : List Fusion.PStep :=
    Fusion.cxSteps (phiF N lw c) (phiF N lw t) a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ with hsteps
  set body : Nat → FormalRV.QParamPPM.Instrument.Step (Density lw) := fun i ↦
    vevalBody (vLeafL N dc lw) vcall (ctx i)
      (.ite g (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) .skip) with hbody
  have hbody_sel : ∀ i, g.eval (ctx i).scope (ctx i).aenv = true →
      body i = Select.runBase dc lw 1 (ctx i) (Fusion.stepsLeaves steps) := fun i hg ↦ by
    funext s
    show (if g.eval (ctx i).scope (ctx i).aenv then
      vevalBody (vLeafL N dc lw) vcall (ctx i)
        (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) s
      else vevalBody (vLeafL N dc lw) vcall (ctx i) .skip s) = _
    rw [if_pos hg, leafL_run, hsteps, ← Fusion.fusedLeaves_cx]
    rfl
  have hbody_skip : ∀ i, g.eval (ctx i).scope (ctx i).aenv = false →
      body i = FormalRV.QParamPPM.Instrument.pureStep := fun i hg ↦ by
    funext s
    show (if g.eval (ctx i).scope (ctx i).aenv then
      vevalBody (vLeafL N dc lw) vcall (ctx i)
        (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) s
      else vevalBody (vLeafL N dc lw) vcall (ctx i) .skip s) = _
    rw [if_neg (by simp [hg])]
    rfl
  have hrun : vevalBody (vLeafL N dc lw) vcall vctx
      (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) =
      FormalRV.QParamPPM.Instrument.runIndices body trips := by
    have e : vevalBody (vLeafL N dc lw) vcall vctx
        (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) =
        FormalRV.QParamPPM.Instrument.runIndices body
          (List.range (vctx.eval hi - vctx.eval lo)) := funext fun s ↦ rfl
    rw [e, Fusion.runIndices_filter body
      (fun i ↦ g.eval (ctx i).scope (ctx i).aenv) hbody_skip]
    rfl
  have hstepOK : ∀ i ∈ trips, ∀ st ∈ steps, st.OK dc lw 1 (ctx i) := fun i hi' st hst ↦ by
    obtain ⟨-, -, hcd', hvt, htl, htd, -, h₀, h₁, h₂⟩ := hfacts i hi'
    have hvci : vWordL N dc lw (ctx i) (.data c) = some (c.lkind, dataWire N vctx c) := by
      rw [hcword i]; exact hvc
    obtain ⟨hd01, hd23, hd45⟩ := hdist i hi'
    have hABi : product lw [(c.lkind, dataWire N vctx c)] * Bw i *
        (product lw [(c.lkind, dataWire N vctx c)] * Bw i) = 1 := by
      rw [hA_prod, Matrix.mul_assoc, ← Matrix.mul_assoc (Bw i), hBA i hi', Matrix.mul_assoc,
        hBsq1 i hi', Matrix.mul_one, hAsq]
    have hABh : (product lw [(c.lkind, dataWire N vctx c)] * Bw i)ᴴ =
        product lw [(c.lkind, dataWire N vctx c)] * Bw i := by
      rw [hA_prod, Matrix.conjTranspose_mul, hAh, hBh1 i hi', hBA i hi']
    simp only [hsteps, Fusion.cxSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl
    · refine ⟨_, vWords_two_phi hvci hvt, fun x hx ↦ ?_, ?_, ?_, h₀, hd01⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨hcd, hcl⟩
        · exact ⟨htd, htl⟩
      · rw [Fusion.product_pair]; exact hABi
      · rw [Fusion.product_pair]; exact hABh
    · refine ⟨_, vWords_one_phi hvci, fun x hx ↦ ?_, ?_, ?_, h₁, hd23⟩
      · rw [List.mem_singleton.mp hx]; exact ⟨hcd, hcl⟩
      · rw [hA_prod]; exact hAsq
      · rw [hA_prod]; exact hAh
    · refine ⟨_, vWords_one_phi hvt, fun x hx ↦ ?_, hBsq1 i hi', hBh1 i hi', h₂, hd45⟩
      rw [List.mem_singleton.mp hx]; exact ⟨htd, htl⟩
  have hop : ∀ i ∈ trips, Fusion.stepsOp dc lw 1 (ctx i) steps =
      Fusion.eigP A + Fusion.eigM A * Bw i := fun i hi' ↦ by
    obtain ⟨-, -, -, hvt, -⟩ := hfacts i hi'
    have hvci : vWordL N dc lw (ctx i) (.data c) = some (c.lkind, dataWire N vctx c) := by
      rw [hcword i]; exact hvc
    have h := Fusion.cx_stepsOp (dc := dc) (lw := lw) (k := 1) (ctx := ctx i) a₀ a₁ a₂ r₀ r₁ r₂
      r₃ r₄ r₅ (vWord_phi_of hvci) (vWord_phi_of hvt) (by rw [hA_prod]; exact hAsq)
      (hBsq1 i hi') (by rw [hA_prod]; exact hBA i hi')
    rw [hA_prod] at h
    exact h
  have hacts1 : ∀ i ∈ trips, Fusion.Acts dc (body i) 64 (Fusion.eigP A + Fusion.eigM A * Bw i)
      (Fusion.stepsPorts dc lw (ctx i) steps) (steps.flatMap (Fusion.PStep.cells (ctx i))) :=
    fun i hi' ↦ by
      have h := Fusion.acts_steps (dc := dc) (lw := lw) (k := 1) (ctx i) steps (hstepOK i hi')
      rw [hop i hi', ← hbody_sel i (htrip i hi').2] at h
      have e : 4 ^ Fusion.injCount steps = 64 := by
        simp [hsteps, Fusion.cxSteps, Fusion.injCount, Fusion.PStep.injs]
      rw [e] at h
      exact h
  have hacts := Fusion.acts_runIndices (dc := dc) trips hacts1
  rw [Fusion.fan_revProd hAsq Bw trips hBA hBB, ← hprod] at hacts
  /- §5. The core, with `m = 8^(2k - 1)`: the block's eight branches against the loop's `64^k`. -/
  have hk : 0 < trips.length := List.length_pos_of_ne_nil hsel
  have h8m : 64 ^ trips.length = 8 * 8 ^ (2 * trips.length - 1) := by
    rw [show (64 : ℕ) = 8 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    congr 1
    omega
  refine simK_fusedCore_all E vcall qcall qcallOK hM hchecks hR₁ hR₂ hA Γ width₁ reserve₁ width₂
    reserve₂ hc hts hfree' (yc := yc) (tws := tws) hvc hcd hvts hdw hyct hkc hBsq hBh hwidth₁
    hwidth₂ (fan_sub vctx env Γ.cur.logical v lo hi g t) hfixAll hloc hw0 (fanPorts vctx v lo hi g [a₀, a₁, a₂])
    (fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅]) hmir' (8 ^ (2 * trips.length - 1))
    (by positivity) _ ?_ hq
  intro s ω Rx hfix hsq
  obtain ⟨S, hS, hlen, hview, hrec⟩ := hacts.2 ω s Rx hfix hsq
  have hfix' := hfix.killSrcs hacts.1
  have hlA : (ω.killSrcs (trips.map fun i ↦ Fusion.stepsPorts dc lw (ctx i) steps).reverse.flatten).Lifts
      A A := (ω.killSrcs _).lifts_wireOp (hfix' yc.val yc.isLt hcd) _
  have hG : (ω.killSrcs (trips.map fun i ↦ Fusion.stepsPorts dc lw (ctx i) steps).reverse.flatten).Lifts
      (Fusion.eigP A + Fusion.eigM A * product lw tws)
      (Fusion.eigP A + Fusion.eigM A * product lw tws) :=
    (ω.killSrcs _).lifts_add (Fusion.lifts_eigP hlA)
      ((ω.killSrcs _).lifts_mul (Fusion.lifts_eigM hlA) (hfix'.lifts hdw))
  refine ⟨(trips.map fun i ↦ Fusion.stepsPorts dc lw (ctx i) steps).reverse.flatten, S,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
    obtain ⟨ops, a, ra, rb, u, hm, hya⟩ := Fusion.stepsPorts_mem (ctx i) steps y hyl
    have ha : a ∈ [a₀, a₁, a₂] := by
      simp only [hsteps, Fusion.cxSteps, List.mem_cons, List.not_mem_nil, or_false,
        Fusion.PStep.inj.injEq] at hm
      rcases hm with h | h | h
      · rw [h.2.1]; simp
      · rw [h.2.1]; simp
      · rw [h.2.1]; simp
    exact ⟨.lit ((ctx i).eval a),
      List.mem_flatMap.mpr ⟨i, hi', List.mem_map.mpr ⟨a, ha, rfl⟩⟩, by rw [hya]; rfl⟩
  · rw [hrun]; exact hS
  · rw [hlen, h8m]
  · intro s' hs'
    rw [hview s' hs', Wiring.view_smul,
      (ω.killSrcs _).lifts_conj hG ((ω.killSrcs _).lifts_conjTranspose hG), h8m]
    congr 1
    push_cast
    rfl
  · intro s' hs' reg j hj
    refine hrec s' hs' reg j (fun hcell ↦ ?_)
    obtain ⟨i, hi', hcell⟩ := List.mem_flatMap.mp hcell
    have key : ∀ r ∈ [r₀, r₁, r₂, r₃, r₄, r₅], (j, reg) = ((ctx i).eval r.idx, r.reg) → False :=
      fun r hr h ↦ hj ({ r with idx := IdxExpr.lit ((ctx i).eval r.idx) } : CSite)
        (List.mem_flatMap.mpr ⟨i, hi', List.mem_map.mpr ⟨r, hr, rfl⟩⟩)
        ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
    simp only [hsteps, Fusion.cxSteps, List.flatMap_cons, List.flatMap_nil, Fusion.PStep.cells,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcell
    rcases hcell with (h | h) | (h | h) | (h | h)
    · exact key r₀ (by simp) h
    · exact key r₁ (by simp) h
    · exact key r₂ (by simp) h
    · exact key r₃ (by simp) h
    · exact key r₄ (by simp) h
    · exact key r₅ (by simp) h

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fusedCore_all
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fan_all

/-! ## §4. The printed fan block simulates the loop

`simK_fanBlock`: the printed block (`fanBlockM`, the merge carrying the family, the extraction
its range, the per-member frame loop) simulates the loop, from `simK_fan_all` through the link
`fanBlockM_sameOk`. The printed program's obligations (`QOK`) give the logicals; the locality
law (`Model.Local.logical_eq_prod`) splits the merged product into the members' commuting
logicals, which is what the frame loop needs. -/

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GPred)
open FormalRV.Compile.Passes.Select (VProg Operand VContext vLeafL PLayout vevalBody VCallAlgebra)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.FanOut

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
  {dc lw k : Nat} {π₁ π₂ : Protocol} {ck : String → Nat}

theorem prod_map_ite {α β : Type*} [Monoid β] (p : α → Bool) (q : α → β) :
    ∀ l : List α, (l.map fun a ↦ if p a then q a else 1).prod = ((l.filter p).map q).prod
  | [] => rfl
  | a :: l => by
      rw [List.map_cons, List.prod_cons, prod_map_ite p q l, List.filter_cons]
      cases p a <;> simp

open FormalRV.Compile.Passes.Select (rvDatabase) in
/-- A trip's literal target grounds as the family member at the trip's binder value. -/
theorem ground_litFactor {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) {v : String}
    (hvd : v ≠ rvDatabase) (lo : IdxExpr) (i : Nat) {t : LFactor} (htp : srcFree t.patch = true)
    (htl : srcFree t.logical = true) :
    env.ground (litFactor (tripCtx vctx v lo i) t) =
      (env.bind v (vctx.eval lo + i)).ground t := by
  have hAi := agrees_bind_source hA hvd (vctx.eval lo + i)
  simp only [Env.ground, litFactor, Env.eval_lit, hAi.eval htp, hAi.eval htl]
  rfl

open FormalRV.Compile.Passes.Select (rvDatabase) in
/-- **The selected targets ground as the fan's selected members**, when the printed mask is the
loop's bracket. -/
theorem fanTargets_ground {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) {v : String}
    (hvd : v ≠ rvDatabase) {lo hi mask : IdxExpr} {g : GPred} {t : LFactor}
    (hlo : srcFree lo = true) (hhi : srcFree hi = true) (hmf : srcFree mask = true)
    (htp : srcFree t.patch = true) (htl : srcFree t.logical = true)
    (hmask : ∀ σ aenv, mask.eval σ aenv = if g.eval σ aenv then 1 else 0) :
    env.target (fanTargets vctx v lo hi g t) = fanGround env (some ⟨v, lo, hi, mask, t⟩) := by
  simp only [fanGround, Fan.points, fanTargets, fanTrips, Env.target, List.map_map,
    List.filter_map, hA.eval hlo, hA.eval hhi]
  congr 1
  · funext i
    exact ground_litFactor hA hvd lo i htp htl
  · apply List.filter_congr
    intro i _
    have hAi := agrees_bind_source hA hvd (vctx.eval lo + i)
    have hm := hAi.eval hmf
    show g.eval (tripCtx vctx v lo i).scope (tripCtx vctx v lo i).aenv =
      ((env.bind v (vctx.eval lo + i)).eval mask != 0)
    rw [hm]
    simp only [VContext.eval, hmask, tripCtx]
    split <;> simp_all

open FormalRV.Compile.Passes.Select (rvDatabase) in
/-- The whole range's targets ground as the fan's range. -/
theorem fanAllTargets_ground {vctx : VContext} {env : Env} (hA : Agrees fams vctx env) {v : String}
    (hvd : v ≠ rvDatabase) {lo hi : IdxExpr} (mask : IdxExpr) {t : LFactor}
    (hlo : srcFree lo = true) (hhi : srcFree hi = true)
    (htp : srcFree t.patch = true) (htl : srcFree t.logical = true) :
    env.target (fanAllTargets vctx v lo hi t) = fanRange env (some ⟨v, lo, hi, mask, t⟩) := by
  simp only [fanRange, Fan.points, fanAllTargets, Env.target, List.map_map, hA.eval hlo,
    hA.eval hhi]
  apply List.map_congr_left
  intro i _
  exact ground_litFactor hA hvd lo i htp htl

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width)))
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

set_option maxHeartbeats 4000000 in
/-- **The printed fan block simulates the loop it replaces**, for a mask that selects at least one
trip. Beyond `simK_fan_all`'s hypotheses: the selected and the whole range's targets ground as the
family does (`hts`, `hall`); the mask reads `0` or `1`; the guard variable `gname` and the frame
bands are fresh for the loop's binder; the extracted blocks lie on the layout (`hwire`) and are
blocks of the locality law `L` (`hvalid`). -/
theorem simK_fanBlock (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR₁ : 0 < π₁.rounds) (hR₂ : 0 < π₂.rounds) {vctx : VContext} {env : Env}
    (hA : Agrees fams vctx env) (Γ : LState) {v : String} {lo hi : IdxExpr} {g : GPred}
    {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat}
    (mask : IdxExpr) (gname : String)
    (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hfree : opsFree [.data c] = true)
    (hkind : c.lkind = .z ∧ t.lkind = .x)
    (hsel : fanTrips vctx v lo hi g ≠ [])
    (hcv : ∀ i, (tripCtx vctx v lo i).eval c.patch = vctx.eval c.patch ∧
      (tripCtx vctx v lo i).eval c.logical = vctx.eval c.logical)
    (hdist : ∀ i ∈ fanTrips vctx v lo hi g,
      ¬ (r₁.reg = r₀.reg ∧
          (tripCtx vctx v lo i).eval r₁.idx = (tripCtx vctx v lo i).eval r₀.idx) ∧
      ¬ (r₃.reg = r₂.reg ∧
          (tripCtx vctx v lo i).eval r₃.idx = (tripCtx vctx v lo i).eval r₂.idx) ∧
      ¬ (r₅.reg = r₄.reg ∧
          (tripCtx vctx v lo i).eval r₅.idx = (tripCtx vctx v lo i).eval r₄.idx))
    (hwidth₁ : ∀ env : Env, env.eval width₁ =
      π₁.rounds * cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : env.eval width₂ =
      π₂.rounds * cksum ck (parentBlocks
        (env.target (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t))))
    (hts : env.target (fanTargets vctx v lo hi g t) = fanGround env (some ⟨v, lo, hi, mask, t⟩))
    (hall : env.target (fanAllTargets vctx v lo hi t) = fanRange env (some ⟨v, lo, hi, mask, t⟩))
    (hmask01 : ∀ j, (env.bind v (env.eval lo + j)).eval mask ≤ 1)
    (hgt : ∀ j, ((env.bind v (env.eval lo + j)).bind gname 0).ground t =
      (env.bind v (env.eval lo + j)).ground t)
    (hband : ∀ j (b : Band), b = Γ.cur.fused₁.selector π₁ ∨
        b = (Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w →
      ((env.bind v (env.eval lo + j)).bind gname 0).eval b.lo = env.eval b.lo ∧
      ((env.bind v (env.eval lo + j)).bind gname 0).eval b.hi = env.eval b.hi)
    (L : M.Local)
    (hvalid : ∀ a ∈ parentBlocks (env.target (ancillaFactor Γ.cur.logical .x ::
      fanAllTargets vctx v lo hi t)), a ∈ L.valid)
    (hwire : ∀ f ∈ env.target (ancillaFactor Γ.cur.logical .x :: fanAllTargets vctx v lo hi t),
      ∃ w, groundWord N dc lw k f = some w)
    (hw0 : 0 < w)
    (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true)
    (hok : LeavesOK N dc lw callOK vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
    (hq : QOK M qcallOK env (fanBlockM π₁ π₂ c ⟨v, lo, hi, mask, t⟩ gname Γ.cur Γ.blk
      width₁ reserve₁ width₂ reserve₂ w)) :
    ∃ K, SimK E env Γ
      (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (fanPorts vctx v lo hi g [a₀, a₁, a₂])
        (fanRecs vctx v lo hi g [r₀, r₁, r₂, r₃, r₄, r₅]))
      (vevalBody (vLeafL N dc lw) vcall vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅))
      (runBody M qcall env (fanBlockM π₁ π₂ c ⟨v, lo, hi, mask, t⟩ gname Γ.cur Γ.blk
        width₁ reserve₁ width₂ reserve₂ w)) K := by
  set fan : Fan := ⟨v, lo, hi, mask, t⟩ with hfan
  set x := ancillaFactor Γ.cur.logical .x with hx
  set ts := fanTargets vctx v lo hi g t with hts_def
  set all : LTarget := x :: fanAllTargets vctx v lo hi t with hall_def
  set c₂ := Γ.cur.fused₂ π₁ reserve₁ with hc₂
  set m : MergedBlock := { c₂.merged π₂ [x] (Γ.blk + 1) with fan := some fan } with hm
  set m' : MergedBlock := c₂.merged π₂ (x :: ts) (Γ.blk + 1) with hm'
  /- §1. The printed program's obligations. -/
  obtain ⟨⟨⟨⟨-, hqP⟩, hq₁, hq₂⟩, hqR⟩, hqc, -⟩ := hq
  have hqm : ∃ P, M.logical (env.target [x] ++ fanGround env (some fan)) = some P := by
    have h := hq₂.2.1.1.1.1
    simpa only [StmtOK, Option.bind_some, Env.mergedTarget] using h
  have hqx : ∀ f ∈ fanRange env (some fan), ∃ P, M.logical [f] = some P := by
    have h := hq₂.2.1.1.1.2
    simpa only [StmtOK] using h
  /- §2. The merged target, split: the ancilla's logical, the members', commuting. -/
  have hmt : env.target [x] ++ fanGround env (some fan) = env.target (x :: ts) := by
    show env.ground x :: fanGround env (some fan) = env.ground x :: env.target ts
    rw [hts]
  obtain ⟨P₂, hP₂⟩ := hqm
  rw [hmt] at hP₂
  have hsel' : fanGround env (some fan) ≠ [] := by
    rw [← hts]
    simpa [ts, Env.target, fanTargets] using hsel
  obtain ⟨y₀, ys, hys⟩ := List.exists_cons_of_ne_nil hsel'
  obtain ⟨Ax, B, hAx, hB, -, -⟩ := L.logical_cons (env.ground x) (env.target ts) P₂ hP₂
  rw [hts, hys] at hB
  obtain ⟨hone, hBprod, hcomm₀⟩ := L.logical_eq_prod y₀ ys B hB
  rw [← hys] at hone hcomm₀ hBprod
  /- §3. The template's obligations. -/
  have hPt : M.logical (env.target ts) = some B := by rw [hts, hys]; exact hB
  have hq' : QOK M qcallOK env (fusedBlockFanM π₁ π₂ c ts all Γ.cur Γ.blk width₁ reserve₁
      width₂ reserve₂ w) := by
    refine ⟨⟨⟨⟨trivial, hqP⟩, hq₁, ?_⟩, hqR⟩, ⟨hqc, ⟨B, hPt⟩⟩, ⟨B, hPt⟩⟩
    refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨⟨⟨?_, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩
    show ∃ P, M.logical (env.mergedTarget (x :: ts) none) = some P
    rw [Env.mergedTarget_none]
    exact ⟨P₂, hP₂⟩
  have hmem : ∀ f ∈ env.target all,
      (∃ w, groundWord N dc lw k f = some w) ∧ ∃ P, M.logical [f] = some P := by
    intro f hf
    refine ⟨hwire f hf, ?_⟩
    simp only [hall_def, Env.target, List.map_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨Ax, hAx⟩
    · exact hqx f (by rw [← hall]; exact hf)
  /- §4. The template simulates the loop. -/
  obtain ⟨K, hK⟩ := simK_fan_all E vcall qcall callOK qcallOK hM hchecks hR₁ hR₂ hA Γ
    width₁ reserve₁ width₂ reserve₂ hc ht hfree hkind hsel hcv hdist hwidth₁ hwidth₂ L hvalid
    hmem hw0 hmir hok hq'
  /- §5. The two second surgeries are one step. -/
  have hsub := fan_sub vctx env Γ.cur.logical v lo hi g t
  have hout : env.eval m'.mout.hi - env.eval m'.mout.lo = 2 * π₂.rounds := by
    simp only [hm', Cursors.merged, Cursors.outcome, Env.eval_add, Env.eval_lit]
    omega
  have hhelper : env.eval m'.manc.hi = env.eval m'.manc.lo + 1 := by
    simp only [hm', Cursors.merged, Cursors.helper, Env.eval_add, Env.eval_lit]
  have hsyn : env.eval (c₂.syndrome width₂).hi - env.eval (c₂.syndrome width₂).lo =
      π₂.rounds * ((parentBlocks (env.target all)).flatMap M.checks).length := by
    rw [flatMap_checks_length hchecks]
    simp only [Cursors.syndrome, Env.eval_add, hwidth₂]
    omega
  have h₂ := (block_implements_over M env qcall (x :: ts) all m' (.lit π₂.rounds)
    (c₂.syndrome width₂) (c₂.parent π₂ width₂) P₂ hP₂ π₂.rounds hR₂ hout hhelper
    (Env.eval_lit _ _) hsub hsyn).1
  have h₁ : ImplementsOn (fun c ↦ c.seam = .idle)
      (runBody M qcall env (fanSurgery [x] m (.lit π₂.rounds) (c₂.syndrome width₂)
        (c₂.parent π₂ width₂)))
      (blockKernelOver M env (x :: ts) all m' P₂ π₂.rounds (c₂.syndrome width₂)) :=
    fanSurgery_implements M env qcall [x] (x :: ts) all m (.lit π₂.rounds) (c₂.syndrome width₂)
      (c₂.parent π₂ width₂) P₂ hP₂ π₂.rounds hR₂ hout hhelper (Env.eval_lit _ _)
      (by show env.target [x] ++ fanGround env (some fan) = _; exact hmt)
      (by show env.target [x] ++ fanRange env (some fan) = _; rw [← hall]; rfl) hsub hsyn
  have hS₂ := runBody_surgery_eq M qcall env [x] (x :: ts) all m m' rfl (.lit π₂.rounds)
    (c₂.syndrome width₂) (c₂.parent π₂ width₂) _ h₁ h₂
  /- §6. The frame loop is the two product frames. -/
  set n := env.eval hi - env.eval lo with hn
  set Q : Nat → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ := fun j ↦
    if j < n ∧ (env.bind v (env.eval lo + j)).eval mask ≠ 0 then M.one ((env.bind v (env.eval lo + j)).ground t) else 1 with hQ
  have hmemsel : ∀ j, j < n → (env.bind v (env.eval lo + j)).eval mask ≠ 0 → (env.bind v (env.eval lo + j)).ground t ∈ fanGround env (some fan) :=
    fun j hj hm0 ↦ by
      simp only [fanGround, Fan.points, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨env.bind v (env.eval lo + j), ⟨⟨j, hj, rfl⟩, by simpa using hm0⟩, rfl⟩
  have hloop := runBody_fanFrames M qcall env v gname lo hi mask (Γ.cur.fused₁.selector π₁)
    ((Γ.cur.fused₃M π₁ π₂ reserve₁ reserve₂).readoutBand w) [t] ts Q
    (fun j hj ↦ by
      by_cases h0 : (env.bind v (env.eval lo + j)).eval mask = 0
      · exact .inl ⟨h0, by simp [hQ, h0]⟩
      · refine .inr ⟨by have := hmask01 j; omega, ?_⟩
        simp only [hQ, Env.target, List.map_cons, List.map_nil, hgt j]
        rw [if_pos (show j < n ∧ (env.bind v (env.eval lo + j)).eval mask ≠ 0 from ⟨hj, h0⟩)]
        exact hone _ (hmemsel j hj h0))
    hband
    (fun i j ↦ by
      simp only [hQ]
      split_ifs with hi' hj'
      · exact hcomm₀ _ (hmemsel i hi'.1 hi'.2) _ (hmemsel j hj'.1 hj'.2)
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_right _)
    (by
      rw [hPt, hBprod]
      congr 1
      have h := prod_map_ite (fun j ↦ decide (j < n ∧ (env.bind v (env.eval lo + j)).eval mask ≠ 0))
        (fun j ↦ M.one ((env.bind v (env.eval lo + j)).ground t)) (List.range n)
      simp only [decide_eq_true_eq] at h
      rw [show (List.range n).map Q = (List.range n).map fun j ↦
          if j < n ∧ (env.bind v (env.eval lo + j)).eval mask ≠ 0 then M.one ((env.bind v (env.eval lo + j)).ground t) else 1 from rfl, h]
      simp only [fanGround, Fan.points, List.map_map, List.filter_map, Function.comp_def]
      congr 2
      apply List.filter_congr
      intro j hj
      have hjn : j < n := List.mem_range.mp hj
      simp only [hfan]
      by_cases h : (env.bind v (env.eval lo + j)).eval mask = 0 <;> simp [h, hjn])
  exact ⟨K, simKR_of_sameOk hK (fanBlockM_sameOk M qcall env π₁ π₂ c fan gname ts all Γ.cur Γ.blk
    width₁ reserve₁ width₂ reserve₂ w hS₂ hloop)⟩

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simK_fanBlock

/-! ## §5. The rules `fanArm` and `fan` simulate -/

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (VProg Operand VContext vLeafL PLayout vevalBody VCallAlgebra
  rvDatabase vbelow vcalls vbinders)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.AddressedPauliMatrix (Density address)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.FanOut

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fams : List String} {N : PLayout}
  {dc lw k : Nat} {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat}

/-- The concrete state after the fused fan block (the selected trips' records and ports, as
literals) is weakened to the rule's state (barriers over the loop's records and ports). -/
theorem rel_fanExit (E : Encoding M N dc lw k) {env : Env} {vctx : VContext} {Γ : LState}
    {π₁ π₂ : Protocol} {reserve₁ reserve₂ : IdxExpr} {w : Nat} {v : String} {lo hi : IdxExpr}
    {g : GPred} (ports : List IdxExpr) (recs : List CSite) {s : SState lw} {t : TState width}
    (hr : Rel E env (Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (fanPorts vctx v lo hi g ports)
      (fanRecs vctx v lo hi g recs)) s t) :
    Rel E env (Γ.afterFanM π₁ π₂ reserve₁ reserve₂ w ports recs) s t := by
  refine rel_exit E (Γ.cur.fused₄M π₁ π₂ reserve₁ reserve₂ w) (Γ.blk + 2)
    (Γ₁ := Γ.afterFusedM π₁ π₂ reserve₁ reserve₂ w (fanPorts vctx v lo hi g ports)
      (fanRecs vctx v lo hi g recs))
    (recs := Γ.recs) (pre := (fanRecs vctx v lo hi g recs).map .barrier) (W := recs)
    (ports := Γ.ports) (ppre := (fanPorts vctx v lo hi g ports).map .mask) (Wp := ports) rfl ?_ EnvAgreeOn.rfl' (fresh_append env _ Γ.recs _ hr.fresh) le_rfl rfl ?_
    EnvAgreeOn.rfl' le_rfl rfl hr
  · intro e he r' i' hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hx
    obtain ⟨hreg, env', hi'⟩ := hc
    refine ⟨r, hr', hreg, Env.mk (tripCtx vctx v lo i).scope [] (tripCtx vctx v lo i).aenv {}
      "LogicalAncilla", ?_⟩
    rw [hi']
    show (tripCtx vctx v lo i).eval r.idx =
      r.idx.eval ((tripCtx vctx v lo i).scope ++ []) (tripCtx vctx v lo i).aenv
    rw [List.append_nil]
    rfl
  · intro e he i' hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hi' : i' = (tripCtx vctx v lo i).eval a := hc _ rfl
    refine ⟨a, ha, fun n hn ↦ ?_⟩
    subst hn
    rw [hi']
    rfl

variable (E : Encoding M N dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)
  (fcallOK : Env → String → List IdxExpr → Prop)

set_option maxHeartbeats 4000000 in
/-- **The `fanArm` rule simulates.** -/
theorem simulates_fanArm (hM : M.Laws) (hchecks : ∀ b, (M.checks b).length = ck b.1)
    (hR : 0 < πm.floor) {F : List Fact} {Γ : LState} {v : String} {lo hi : IdxExpr} {g : GPred}
    {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {w : Nat}
    (G mask : IdxExpr) (gname : String) (width₁ reserve₁ width₂ reserve₂ : IdxExpr)
    (hc : c.lfam ∈ fams) (ht : t.lfam ∈ fams) (hfree : opsFree [.data c] = true)
    (hkind : c.lkind = .z ∧ t.lkind = .x) (hvd : v ≠ rvDatabase)
    (hsrc : [lo, hi, mask, G, t.patch, t.logical].all srcFree = true)
    (hG : Fact.nz G ∈ F)
    (hselG : ∀ vctx : VContext, vctx.eval G ≠ 0 → fanTrips vctx v lo hi g ≠ [])
    (hmask : ∀ (σ : VarEnv) (aenv : ArrEnv), mask.eval σ aenv = if g.eval σ aenv then 1 else 0)
    (hcv : ∀ (vctx : VContext) (i : Nat), (tripCtx vctx v lo i).eval c.patch = vctx.eval c.patch ∧
      (tripCtx vctx v lo i).eval c.logical = vctx.eval c.logical)
    (hdist : ∀ vctx : VContext, ∀ i ∈ fanTrips vctx v lo hi g,
      ¬ (r₁.reg = r₀.reg ∧
          (tripCtx vctx v lo i).eval r₁.idx = (tripCtx vctx v lo i).eval r₀.idx) ∧
      ¬ (r₃.reg = r₂.reg ∧
          (tripCtx vctx v lo i).eval r₃.idx = (tripCtx vctx v lo i).eval r₂.idx) ∧
      ¬ (r₅.reg = r₄.reg ∧
          (tripCtx vctx v lo i).eval r₅.idx = (tripCtx vctx v lo i).eval r₄.idx))
    (hgt : ∀ (e : Env) (y : Nat), (e.bind gname y).ground t = e.ground t)
    (hband : ∀ (e : Env) (x y : Nat) (b : Band),
      b = Γ.cur.fused₁.selector (πm.at [c, ancillaFactor Γ.cur.logical .z]) ∨
        b = (Γ.cur.fused₃M (πm.at [c, ancillaFactor Γ.cur.logical .z])
          (πm.at [ancillaFactor Γ.cur.logical .x, t]) reserve₁ reserve₂).readoutBand w →
      ((e.bind v x).bind gname y).eval b.lo = e.eval b.lo ∧
        ((e.bind v x).bind gname y).eval b.hi = e.eval b.hi)
    (hwidth₁ : ∀ env : Env, env.eval width₁ = (πm.at [c, ancillaFactor Γ.cur.logical .z]).rounds *
      cksum ck (parentBlocks (env.target [c, ancillaFactor Γ.cur.logical .z])))
    (hwidth₂ : ∀ env : Env, env.eval width₂ = (πm.at [ancillaFactor Γ.cur.logical .x, t]).rounds *
      cksum ck (parentBlocks (env.extractParents [ancillaFactor Γ.cur.logical .x]
        (some ⟨v, lo, hi, mask, t⟩))))
    (hw0 : 0 < w)
    (hmir : [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) = true) :
    Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ
      (Γ.afterFanM (πm.at [c, ancillaFactor Γ.cur.logical .z])
        (πm.at [ancillaFactor Γ.cur.logical .x, t]) reserve₁ reserve₂ w [a₀, a₁, a₂]
        [r₀, r₁, r₂, r₃, r₄, r₅])
      (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)
      (fanBlockM (πm.at [c, ancillaFactor Γ.cur.logical .z])
        (πm.at [ancillaFactor Γ.cur.logical .x, t]) c ⟨v, lo, hi, mask, t⟩ gname Γ.cur Γ.blk
        width₁ reserve₁ width₂ reserve₂ w) := by
  intro vctx env hA _ _ _ hok hq hfan hF _
  have hs := List.all_eq_true.mp hsrc
  have hlo : srcFree lo = true := hs lo (by simp)
  have hhi : srcFree hi = true := hs hi (by simp)
  have hmf : srcFree mask = true := hs mask (by simp)
  have hGf : srcFree G = true := hs G (by simp)
  have htp : srcFree t.patch = true := hs t.patch (by simp)
  have htl : srcFree t.logical = true := hs t.logical (by simp)
  set x := ancillaFactor Γ.cur.logical .x with hx
  have hGv : vctx.eval G ≠ 0 := by rw [← hA.eval hGf]; exact hF _ hG
  have hts := fanTargets_ground hA hvd hlo hhi hmf htp htl hmask
  have hall := fanAllTargets_ground hA hvd mask hlo hhi htp htl (t := t)
  have hEP : env.extractParents [x] (some ⟨v, lo, hi, mask, t⟩) =
      env.target (x :: fanAllTargets vctx v lo hi t) := by
    show env.ground x :: fanRange env (some ⟨v, lo, hi, mask, t⟩) =
      env.ground x :: env.target (fanAllTargets vctx v lo hi t)
    rw [hall]
  obtain ⟨L, hL⟩ : ∃ L : M.Local, ∀ f ∈ env.extractParents [x] (some ⟨v, lo, hi, mask, t⟩),
      address f ∈ L.valid ∧ wireOf N dc lw k f := hfan.1.1.2.2.2.1.1.1.2
  rw [hEP] at hL
  have hvalid : ∀ a ∈ parentBlocks (env.target (x :: fanAllTargets vctx v lo hi t)),
      a ∈ L.valid := by
    intro a ha
    rw [parentBlocks, List.mem_eraseDups] at ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    exact (hL f hf).1
  obtain ⟨K, hK⟩ := simK_fanBlock E vcall qcall callOK qcallOK hM hchecks
    (πm.at_rounds_pos hR _) (πm.at_rounds_pos hR _) hA Γ mask gname width₁ reserve₁ width₂
    reserve₂ hc ht hfree hkind (hselG vctx hGv) (hcv vctx) (hdist vctx) hwidth₁
    (by rw [hwidth₂ env, hEP]) hts hall
    (fun j ↦ by simp only [Env.eval, hmask]; split <;> omega)
    (fun j ↦ hgt _ 0) (fun j b hb ↦ hband env _ 0 b hb) L hvalid (fun f hf ↦ (hL f hf).2)
    hw0 hmir hok hq
  exact ⟨K, simKR_mono hK (fun _ _ h ↦ h) (fun _ _ h ↦ rel_fanExit E _ _ h)⟩

/-- **The `fan` rule simulates**: the loop is its guarded form, since where the guard fails no
trip is selected and the loop is the identity. -/
theorem simulates_fan {F : List Fact} {Γ Γ' : LState} {v : String} {lo hi : IdxExpr} {g : GPred}
    {c t : LFactor} {a₀ a₁ a₂ : IdxExpr} {r₀ r₁ r₂ r₃ r₄ r₅ : CSite} {q : Prog} (p : GPred)
    (hp : ∀ vctx : VContext, p.eval vctx.scope vctx.aenv = false → fanTrips vctx v lo hi g = [])
    (ih : Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ Γ'
      (.ite p (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) .skip) q) :
    Simulates E vcall qcall R P callOK qcallOK fcallOK fams C bound F Γ Γ'
      (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) q := by
  intro vctx env hA hvis hglob hbind hok hq hfan hF hC
  have hok' : LeavesOK N dc lw callOK vctx
      (.ite p (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) .skip) := by
    simp only [LeavesOK]
    split
    · exact hok
    · trivial
  obtain ⟨K, hK⟩ := ih vctx env hA (by simpa [vbelow, vcalls, fanV] using hvis) hglob
    (by simp [vbinders, vbelow, vcalls, fanV]) hok' hq hfan hF hC
  refine ⟨K, simKR_congr hK ?_ rfl⟩
  funext s
  by_cases hpv : p.eval vctx.scope vctx.aenv = true
  · show _ = (if p.eval vctx.scope vctx.aenv then _ else _)
    rw [if_pos hpv]
  · have hpf : p.eval vctx.scope vctx.aenv = false := by simpa using hpv
    show _ = (if p.eval vctx.scope vctx.aenv then _ else _)
    rw [if_neg hpv]
    have hnone := hp vctx hpf
    set body : Nat → FormalRV.QParamPPM.Instrument.Step (Density lw) := fun i ↦
      vevalBody (vLeafL N dc lw) vcall (tripCtx vctx v lo i)
        (.ite g (.leaf (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)) .skip) with hbody
    have hrun : vevalBody (vLeafL N dc lw) vcall vctx (fanV v lo hi g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) =
        FormalRV.QParamPPM.Instrument.runIndices body (List.range (vctx.eval hi - vctx.eval lo)) :=
      funext fun _ ↦ rfl
    rw [hrun, Fusion.runIndices_filter body
      (fun i ↦ g.eval (tripCtx vctx v lo i).scope (tripCtx vctx v lo i).aenv) (fun i hg ↦ by
        funext s'
        show (if g.eval (tripCtx vctx v lo i).scope (tripCtx vctx v lo i).aenv then _ else _) = _
        rw [if_neg (by simp [hg])]
        rfl)]
    have hf : (List.range (vctx.eval hi - vctx.eval lo)).filter
        (fun i ↦ g.eval (tripCtx vctx v lo i).scope (tripCtx vctx v lo i).aenv) = [] := hnone
    rw [hf]
    rfl

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean simulates_fanArm
open FormalRV.Compile.Passes.LayoutM in
#verify_clean simulates_fan
