import FormalRV.Compile.Passes.QecMixture

/-!
# The lattice-surgery measurement template, as a theorem about its statements

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §3.2 ("template theorem").  OCaml twin:
`Local_plan.measurement_body`, which L5 instantiates for every source Pauli measurement.

`surgeryBlock` is the eight-statement block exactly as the compiler prints it:

```
alloc ancilla[h];  prepare |+> -> ancilla[h];  alloc ancilla[K]
merge M = merge L with ancilla[h] checks ancilla[K] -> c[O]      d rounds of P̄⊗X_a, X_a
extract M rounds=d using ancilla[A] -> syndrome[Y]              d rounds of every parent stabilizer
decode rounds=d syndrome[Y];  decode rounds=d c[O]
L = split M                                                     Z_a, discard a
```

`surgeryBlock_measures` is proved from the per-statement semantics (`QecSemantics.lean`), not
from a recogniser.  Its conclusion is exact, not marginal: the final mixture has exactly two
configurations.  In branch `b` the state is `Π_b ρ Π_b` (the projective measurement of the
logical product `P̄`), every connection bit of `c[O]` reads `b`, every bare bit and every
syndrome bit reads `0`, and the helper is released.  Nothing outside `c[O]` and `syndrome[Y]`
is written.

Hypotheses: the model's stabilizer laws, the state in the codespace of every parent block, and
the protocol's own width equations.  The last are consequences of how L5 sizes the template;
at a parameter point they are decidable.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.QecSemantics

open Matrix Classical FormalRV.QParamQEC.Syntax FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.QEC.Semantics.Instr FormalRV.PauliRotation
open FormalRV.QEC.Parametric (IdxExpr)
open scoped Kronecker

/-! ## §1. The template -/

/-- The extraction site of a merged block `name`: its parents are the merged operands. -/
def extractionSite (target : LTarget) (name : String) (syndrome parent : Band) : ExtractSite :=
  { eblk := { fam := name, blk := .lit 0, log := .lit 0 }, edst := syndrome
    eblocks := target.length, eanc := some parent, eparents := some target }

/-- The eight statements, nested as OCaml `seq_all` nests them (to the left). -/
def surgeryBlock (target : LTarget) (m : MergedBlock) (rounds : IdxExpr)
    (syndrome parent : Band) : Prog :=
  let inner : Prog :=
    .seq (.seq (.seq (.seq (.stmt (.mergeOp target (some m)))
      (.stmt (.extract rounds (some (extractionSite target m.mname syndrome parent)))))
      (.stmt (.decode rounds (some (.cSyn, syndrome)))))
      (.stmt (.decode rounds (some (.cRec, m.mout)))))
      (.stmt (.split (some { sblk := m.mname, yields := target })))
  .seq (.seq (.seq (.stmt (.alloc .phys m.manc)) (.stmt (.prepPlus m.manc)))
    (.stmt (.alloc .phys m.mcheckAnc))) inner

/-! ## §2. The records the template leaves -/

/-- After `k` merge rounds whose connection checks read `b` and whose bare checks read `0`. -/
def mergedRecords (r : Nat → Bool) (o : Nat) (b : Bool) : Nat → Nat → Bool
  | 0 => r
  | k + 1 => Function.update (Function.update (mergedRecords r o b k) (o + 2 * k) b)
      (o + 2 * k + 1) false

/-- After the syndrome bits `[y, y + n)` all read `0`. -/
def clearedSyndrome (s : Nat → Bool) (y : Nat) : Nat → Nat → Bool
  | 0 => s
  | k + 1 => Function.update (clearedSyndrome s y k) (y + k) false

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ## §3. Matrix facts -/

theorem X1_hermitian : X1.conjTranspose = X1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X1]

theorem zeroState_trace : Matrix.trace zeroState = 1 := by
  simp [Matrix.trace, zeroState]

omit [Fintype d] [DecidableEq d] in
theorem connection_hermitian (P : Matrix d d ℂ) (hP : P.conjTranspose = P) :
    (P ⊗ₖ X1).conjTranspose = P ⊗ₖ X1 := by
  rw [Matrix.conjTranspose_kronecker, hP, X1_hermitian]

omit [Fintype d] in
theorem bare_hermitian : ((1 : Matrix d d ℂ) ⊗ₖ X1).conjTranspose = (1 : Matrix d d ℂ) ⊗ₖ X1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, X1_hermitian]

/-- A connection measurement on a product with the prepared helper measures `P̄` on the data. -/
theorem connection_measure (P R : Matrix d d ℂ) (hP : P.conjTranspose = P) (c : Bool) :
    extractCheck (P ⊗ₖ X1) (R ⊗ₖ plusState) c = sourceBranch P R c ⊗ₖ plusState := by
  rw [extractCheck_eq _ _ (connection_hermitian P hP), connection_left,
    connection_right, sourceBranch]

/-- A bare check on a product with the prepared helper reads `0` deterministically. -/
theorem bare_measure (R : Matrix d d ℂ) (e : Bool) :
    extractCheck ((1 : Matrix d d ℂ) ⊗ₖ X1) (R ⊗ₖ plusState) e =
      if e then 0 else R ⊗ₖ plusState := by
  rw [extractCheck_eq _ _ bare_hermitian, bare_left]
  cases e
  · simp only [Bool.false_eq_true, ite_false]
    rw [bare_right]; simp
  · simp

/-- A parent stabilizer that fixes the data reads `0` deterministically. -/
theorem parent_measure (S R : Matrix d d ℂ) (hS : S.conjTranspose = S) (hl : S * R = R)
    (hr : R * S = R) (e : Bool) :
    extractCheck (S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (R ⊗ₖ plusState) e =
      if e then 0 else R ⊗ₖ plusState := by
  apply extractCheck_fixed
  · rw [Matrix.conjTranspose_kronecker, hS, Matrix.conjTranspose_one]
  · rw [← Matrix.mul_kronecker_mul, hl, Matrix.one_mul]
  · rw [← Matrix.mul_kronecker_mul, hr, Matrix.mul_one]

/-! ## §4. The merge phase -/

/-- Two measurements in sequence: four branches, in outcome order. -/
theorem schedule_pair (A B : Q d) (σ₁ σ₂ : Bool → Config → Config) (s : State d) :
    (Kernel.schedule [(A, σ₁), (B, σ₂)]).apply s =
      [ (σ₂ false (σ₁ false s.config)).with (extractCheck B (extractCheck A s.quantum false) false),
        (σ₂ true (σ₁ false s.config)).with (extractCheck B (extractCheck A s.quantum false) true),
        (σ₂ false (σ₁ true s.config)).with (extractCheck B (extractCheck A s.quantum true) false),
        (σ₂ true (σ₁ true s.config)).with (extractCheck B (extractCheck A s.quantum true) true) ] :=
  rfl

/-- The configuration of merge branch `b` after `k` rounds. -/
def mergeConfig (c : Config) (o : Nat) (b : Bool) (k : Nat) : Config :=
  { c with records := mergedRecords c.records o b k }

omit [Fintype d] in
theorem mergeSchedule_succ (P : Matrix d d ℂ) (o k : Nat) :
    mergeSchedule P o (k + 1) = mergeSchedule P o k ++
      [(P ⊗ₖ X1, Config.writeRec (o + 2 * k)),
       ((1 : Matrix d d ℂ) ⊗ₖ X1, Config.writeRec (o + 2 * k + 1))] := by
  simp [mergeSchedule, List.range_succ, List.flatMap_append]

set_option backward.isDefEq.respectTransparency false in
/-- One further round on a branch already holding `Π_b ρ Π_b ⊗ |+⟩`. -/
theorem round_on_branch (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (hInv : P * P = 1)
    (c : Config) (o k : Nat) (b : Bool) :
    mix ((Kernel.schedule [(P ⊗ₖ X1, Config.writeRec (o + 2 * k)),
        ((1 : Matrix d d ℂ) ⊗ₖ X1, Config.writeRec (o + 2 * k + 1))]).apply
        ((mergeConfig c o b k).with (sourceBranch P ρ b ⊗ₖ plusState))) =
      mix [(mergeConfig c o b (k + 1)).with (sourceBranch P ρ b ⊗ₖ plusState)] := by
  rw [schedule_pair]
  simp only [Config.with_config, Config.with_quantum, connection_measure P _ hP,
    sourceBranch_sourceBranch P ρ hInv, bare_measure]
  funext c'
  cases b <;>
    simp [mix_cons, mergeConfig, mergedRecords, Config.writeRec, Config.with, State.config]

set_option backward.isDefEq.respectTransparency false in
/-- The first round turns one branch into the two measurement branches. -/
theorem first_round (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (c : Config) (o : Nat) :
    mix ((Kernel.schedule (mergeSchedule P o 1)).apply (c.with (ρ ⊗ₖ plusState))) =
      mix [(mergeConfig c o false 1).with (sourceBranch P ρ false ⊗ₖ plusState),
           (mergeConfig c o true 1).with (sourceBranch P ρ true ⊗ₖ plusState)] := by
  have h1 : mergeSchedule P o 1 = [(P ⊗ₖ X1, Config.writeRec (o + 2 * 0)),
      ((1 : Matrix d d ℂ) ⊗ₖ X1, Config.writeRec (o + 2 * 0 + 1))] := rfl
  rw [h1, schedule_pair]
  simp only [Config.with_config, Config.with_quantum, connection_measure P _ hP, bare_measure]
  funext c'
  simp [mix_cons, mergeConfig, mergedRecords, Config.writeRec, Config.with, State.config]

/-- **The merge phase.**  After `R ≥ 1` rounds the mixture is the two measurement branches. -/
theorem merge_phase (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (hInv : P * P = 1)
    (c : Config) (o : Nat) :
    ∀ R, 0 < R →
      mix ((Kernel.schedule (mergeSchedule P o R)).apply (c.with (ρ ⊗ₖ plusState))) =
        mix [(mergeConfig c o false R).with (sourceBranch P ρ false ⊗ₖ plusState),
             (mergeConfig c o true R).with (sourceBranch P ρ true ⊗ₖ plusState)]
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => first_round P ρ hP c o
  | k + 2, _ => by
      rw [mergeSchedule_succ, Kernel.schedule_append]
      rw [mix_flatMap_congr (Kernel.schedule_additive _) (merge_phase P ρ hP hInv c o (k + 1)
        (Nat.succ_pos k))]
      funext c'
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, mix_append]
      rw [congrFun (round_on_branch P ρ hP hInv c o (k + 1) false) c',
        congrFun (round_on_branch P ρ hP hInv c o (k + 1) true) c']
      simp [mix_cons]

/-! ## §5. The extraction phase -/

omit [Fintype d] [DecidableEq d] in
theorem extractSchedule_succ (checks : List (Matrix d d ℂ)) (y n : Nat) :
    extractSchedule checks y (n + 1) = extractSchedule checks y n ++
      [((checks.getD (n % checks.length) 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ),
        Config.writeSyn (y + n))] := by
  simp [extractSchedule, List.range_succ]

omit [Fintype d] [DecidableEq d] in
theorem extract_writes (checks : List (Matrix d d ℂ)) (y : Nat) (c : Config) :
    ∀ n, (extractSchedule checks y n).foldl (fun c p ↦ p.2 false c) c =
      { c with syndrome := clearedSyndrome c.syndrome y n }
  | 0 => rfl
  | n + 1 => by
      rw [extractSchedule_succ, List.foldl_append, extract_writes checks y c n]
      rfl

omit [Fintype d] [DecidableEq d] in
/-- Every scheduled extraction measures one of the parent stabilizers. -/
theorem extract_member (checks : List (Matrix d d ℂ)) (y n : Nat) :
    ∀ p ∈ extractSchedule checks y (n * checks.length),
      ∃ S ∈ checks, p.1 = S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro p hp
  simp only [extractSchedule, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hlen : 0 < checks.length := by
    rcases Nat.eq_zero_or_pos checks.length with h | h
    · rw [h, Nat.mul_zero] at hi; exact absurd hi (Nat.not_lt_zero i)
    · exact h
  refine ⟨checks.getD (i % checks.length) 0, ?_, rfl⟩
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt i hlen)]
  exact List.getElem_mem _

/-- **The extraction phase.**  On a measurement branch, every parent check reads `0`. -/
theorem extract_phase (M : Model d) (hM : M.Laws) (P ρ : Matrix d d ℂ) (t : List GroundFactor)
    (hP : M.logical t = some P) (hcode : M.InCodespace (parentBlocks t) ρ) (y R : Nat)
    (c : Config) (b : Bool) :
    mix ((Kernel.schedule (extractSchedule ((parentBlocks t).flatMap M.checks) y
        (R * ((parentBlocks t).flatMap M.checks).length))).apply
          (c.with (sourceBranch P ρ b ⊗ₖ plusState))) =
      mix [({ c with syndrome :=
        (clearedSyndrome c.syndrome y (R * ((parentBlocks t).flatMap M.checks).length)) } :
          Config).with (sourceBranch P ρ b ⊗ₖ plusState)] := by
  rw [schedule_fixed, extract_writes]
  intro p hp
  obtain ⟨S, hS, hp1⟩ := extract_member _ y R p hp
  obtain ⟨blk, hblk, hSb⟩ := List.mem_flatMap.mp hS
  have hfix := hcode blk hblk S hSb
  have hstab := source_branch_stabilized P S ρ b hfix.1 hfix.2 (hM.check_commutes t P hP S hS)
  have hm := parent_measure S (sourceBranch P ρ b) (hM.check_hermitian blk S hSb) hstab.1 hstab.2
  rw [hp1]
  exact ⟨by rw [hm]; rfl, by rw [hm]; rfl⟩

/-! ## §6. The split -/

theorem splitBranch_add (z : Bool) (x y : Q d) :
    splitBranch z (x + y) = splitBranch z x + splitBranch z y := by
  simp only [splitBranch, Matrix.mul_add, Matrix.add_mul, discardAncilla_add]

noncomputable def Kernel.split : Kernel d := fun c ↦
  [({ c with seam := .idle }, fun q ↦ splitBranch false q ⊗ₖ zeroState),
   ({ c with seam := .idle }, fun q ↦ splitBranch true q ⊗ₖ zeroState)]

theorem Kernel.split_additive : (Kernel.split (d := d)).Additive := by
  intro c p hp x y
  simp only [Kernel.split, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp only [splitBranch_add, Matrix.add_kronecker]

/-- **The split.**  Both helper outcomes carry half the weight and are not recorded. -/
theorem split_phase (P ρ : Matrix d d ℂ) (c : Config) (b : Bool) :
    mix ((Kernel.split (d := d)).apply (c.with (sourceBranch P ρ b ⊗ₖ plusState))) =
      mix [({ c with seam := .idle } : Config).with (sourceBranch P ρ b ⊗ₖ zeroState)] := by
  simp only [Kernel.split, Kernel.apply, List.map_cons, List.map_nil, Config.with_config,
    Config.with_quantum, splitBranch_tensor]
  rw [mix_cons_cons_same, ← Matrix.add_kronecker, ← add_smul]
  norm_num

/-! ## §7. Seam bookkeeping -/

/-- A measurement destination changes records or syndrome, never the seam. -/
theorem schedule_seam :
    ∀ (sched : List (Q d × (Bool → Config → Config))),
      (∀ p ∈ sched, ∀ b c, (p.2 b c).seam = c.seam) →
      ∀ (s t : State d), t ∈ (Kernel.schedule sched).apply s → t.seam = s.seam
  | [], _, s, t, ht => by
      simp only [Kernel.schedule, Kernel.apply, Kernel.relabel, List.map_cons, List.map_nil,
        List.mem_singleton] at ht
      subst ht; rfl
  | (O, σ) :: rest, h, s, t, ht => by
      rw [Kernel.schedule, Kernel.apply_andThen, List.mem_flatMap] at ht
      obtain ⟨u, hu, ht⟩ := ht
      rw [schedule_seam rest (fun p hp ↦ h p (List.mem_cons_of_mem _ hp)) u t ht]
      simp only [Kernel.apply, Kernel.measure, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> exact h (O, σ) (List.mem_cons_self ..) _ _

omit [Fintype d] in
theorem mergeSchedule_seam (P : Matrix d d ℂ) (o R : Nat) :
    ∀ p ∈ mergeSchedule P o R, ∀ b c, (p.2 b c).seam = c.seam := by
  intro p hp b c
  simp only [mergeSchedule, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  obtain ⟨k, _, hk | hk⟩ := hp <;> subst hk <;> rfl

omit [Fintype d] [DecidableEq d] in
theorem extractSchedule_seam (checks : List (Matrix d d ℂ)) (y n : Nat) :
    ∀ p ∈ extractSchedule checks y n, ∀ b c, (p.2 b c).seam = c.seam := by
  intro p hp b c
  simp only [extractSchedule, List.mem_map] at hp
  obtain ⟨i, _, rfl⟩ := hp
  rfl

/-! ## §8. What each statement of the block does under the protocol's preconditions -/

variable (M : Model d) (env : Env)

theorem runBody_seq (call : CallAlgebra d) (a b : Prog) (s : State d) :
    runBody M call env (.seq a b) s = follow (runBody M call env a s) (runBody M call env b) := rfl

theorem runBody_stmt (call : CallAlgebra d) (i : Stmt) :
    runBody M call env (.stmt i) = stmt M env i := rfl

theorem stmt_alloc (reg : AllocReg) (band : Band) :
    stmt M env (.alloc reg band) = pureStep := rfl

theorem stmt_decode (rounds : IdxExpr) (x : Option (CReg × Band)) :
    stmt M env (.decode rounds x) = pureStep := rfl

theorem stmt_prepPlus (band : Band) (s : State d) (hs : s.seam = .idle)
    (hw : env.eval band.hi = env.eval band.lo + 1) :
    stmt M env (.prepPlus band) s =
      pureStep { s with quantum := discardAncilla s.quantum ⊗ₖ plusState,
                        seam := .prepared (env.physAt band.lo) } := by
  simp [stmt, hs, hw]

theorem stmt_merge (target : LTarget) (m : MergedBlock) (s : State d)
    (P : Matrix d d ℂ) (hP : M.logical (env.target target) = some P) (R : Nat) (hR : 0 < R)
    (hw : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R)
    (hs : s.seam = .prepared (env.physAt m.manc.lo)) (hfan : m.fan = none := by rfl) :
    stmt M env (.mergeOp target (some m)) s =
      measureSeq (mergeSchedule P (env.recAt m.mout.lo) R)
        { s with seam := .merged m.mname (env.target target) (env.physAt m.manc.lo) } := by
  have hdiv : 2 * R / 2 = R := by omega
  have hpos : 0 < 2 * R := by omega
  simp [stmt, hs, hfan, hP, hw, hdiv, hpos]

theorem stmt_extract (target : LTarget) (name : String) (rounds : IdxExpr)
    (syndrome parent : Band) (h : Nat) (R : Nat) (hrounds : env.eval rounds = R)
    (hsyn : env.eval syndrome.hi - env.eval syndrome.lo =
      R * ((parentBlocks (env.target target)).flatMap M.checks).length) :
    ImplementsOn (fun c ↦ c.seam = .merged name (env.target target) h)
      (stmt M env (.extract rounds (some (extractionSite target name syndrome parent))))
      (Kernel.schedule (extractSchedule ((parentBlocks (env.target target)).flatMap M.checks)
        (env.synAt syndrome.lo) (R *
        ((parentBlocks (env.target target)).flatMap M.checks).length))) := by
  intro s hs
  have hs' : s.seam = .merged name (env.target target) h := hs
  have hm := implements_measureSeq (extractSchedule ((parentBlocks (env.target target)).flatMap
    M.checks) (env.synAt syndrome.lo)
    (R * ((parentBlocks (env.target target)).flatMap M.checks).length)) s trivial
  simp only [stmt, extractionSite, hs', Env.extractParents_none, List.Subset.refl, and_self,
    ite_true, hrounds, hsyn]
  exact hm

theorem stmt_split (target : LTarget) (name : String) (h : Nat) :
    ImplementsOn (fun c ↦ c.seam = .merged name (env.target target) h)
      (stmt M env (.split (some { sblk := name, yields := target }))) Kernel.split := by
  intro s hs
  have hs' : s.seam = .merged name (env.target target) h := hs
  simp only [stmt, hs', List.prefix_refl, and_self, ite_true]
  rfl

/-! ## §9. The block -/

/-- The state of measurement branch `b` after the whole block. -/
noncomputable def surgeryOutcome (P ρ : Matrix d d ℂ) (r y : Nat → Bool)
    (z : FormalRV.QParamPPM.CReg → Nat → Bool) (o ys R n : Nat) (b : Bool) : State d :=
  (⟨mergedRecords r o b R, clearedSyndrome y ys n, .idle, z⟩ : Config).with
    (sourceBranch P ρ b ⊗ₖ zeroState)

/-- The source outcome of the block is the parity of its final check pair: in branch `b` the
final connection bit reads `b` and the final bare bit reads `0`. -/
theorem surgeryOutcome_final_pair (r : Nat → Bool) (o : Nat) (b : Bool) (R : Nat) :
    mergedRecords r o b (R + 1) (o + 2 * R) = b ∧
      mergedRecords r o b (R + 1) (o + 2 * R + 1) = false := by
  simp [mergedRecords, Function.update]

/-- **The surgery template implements the logical Pauli measurement.**

Run statement by statement from a closed state `ρ ⊗ |0⟩` in the codespace of every parent
block, the eight-statement block ends, as a mixture, in exactly two branches: branch `b` holds
`Π_b ρ Π_b` for the logical product `P̄`, its merge records read `b` (connection) and `0`
(bare) in every round, its syndrome band reads all `0`, and the helper is released. -/
theorem surgeryBlock_measures (hM : M.Laws) (call : CallAlgebra d)
    (target : LTarget) (m : MergedBlock) (rounds : IdxExpr) (syndrome parent : Band)
    (P : Matrix d d ℂ) (hP : M.logical (env.target target) = some P)
    (R : Nat) (hRpos : 0 < R)
    (hout : env.eval m.mout.hi - env.eval m.mout.lo = 2 * R)
    (hhelper : env.eval m.manc.hi = env.eval m.manc.lo + 1)
    (hrounds : env.eval rounds = R)
    (hsyn : env.eval syndrome.hi - env.eval syndrome.lo =
      R * ((parentBlocks (env.target target)).flatMap M.checks).length)
    (ρ : Matrix d d ℂ) (hcode : M.InCodespace (parentBlocks (env.target target)) ρ)
    (r y : Nat → Bool) (z : FormalRV.QParamPPM.CReg → Nat → Bool)
    (hfan : m.fan = none := by rfl) :
    ∃ L, runBody M call env (surgeryBlock target m rounds syndrome parent)
        ⟨ρ ⊗ₖ zeroState, r, y, .idle, z⟩ = .ok L ∧
      mix L = mix [surgeryOutcome P ρ r y z (env.recAt m.mout.lo) (env.synAt syndrome.lo) R
          (R * ((parentBlocks (env.target target)).flatMap M.checks).length) false,
        surgeryOutcome P ρ r y z (env.recAt m.mout.lo) (env.synAt syndrome.lo) R
          (R * ((parentBlocks (env.target target)).flatMap M.checks).length) true] := by
  have hPh := hM.logical_hermitian _ P hP
  have hPi := hM.logical_involution _ P hP
  -- the merged, prepared state after `alloc; prepare |+>; alloc`
  let c1 : Config := ⟨r, y, .merged m.mname (env.target target) (env.physAt m.manc.lo), z⟩
  have hdisc : discardAncilla (ρ ⊗ₖ zeroState) = ρ := by
    rw [discardAncilla_tensor, zeroState_trace, one_smul]
  have hprep := stmt_prepPlus M env m.manc ⟨ρ ⊗ₖ zeroState, r, y, .idle, z⟩ rfl hhelper
  have hmerge : stmt M env (.mergeOp target (some m))
      ⟨ρ ⊗ₖ plusState, r, y, .prepared (env.physAt m.manc.lo), z⟩ =
      measureSeq (mergeSchedule P (env.recAt m.mout.lo) R) (c1.with (ρ ⊗ₖ plusState)) :=
    stmt_merge M env target m _ P hP R hRpos hout rfl hfan
  -- the merge output
  let L1 := (Kernel.schedule (mergeSchedule P (env.recAt m.mout.lo) R)).apply
    (c1.with (ρ ⊗ₖ plusState))
  have hL1 : measureSeq (mergeSchedule P (env.recAt m.mout.lo) R) (c1.with (ρ ⊗ₖ plusState)) =
      .ok L1 := implements_measureSeq _ _ trivial
  have hL1seam : ∀ t ∈ L1, t.config.seam = c1.seam := fun t ht ↦
    schedule_seam _ (mergeSchedule_seam P _ R) _ t ht
  -- the extraction output
  let Kx := Kernel.schedule (extractSchedule ((parentBlocks (env.target target)).flatMap M.checks)
    (env.synAt syndrome.lo) (R * ((parentBlocks (env.target target)).flatMap M.checks).length))
  have hx := stmt_extract M env target m.mname rounds syndrome parent (env.physAt m.manc.lo) R
    hrounds hsyn
  have hsp := stmt_split M env target m.mname (env.physAt m.manc.lo)
  have hL2seam : ∀ t ∈ L1.flatMap Kx.apply, t.config.seam = c1.seam := by
    intro t ht
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    exact (schedule_seam _ (extractSchedule_seam _ _ _) u t ht).trans (hL1seam u hu)
  refine ⟨(L1.flatMap Kx.apply).flatMap Kernel.split.apply, ?_, ?_⟩
  · -- the run, statement by statement
    simp only [surgeryBlock, runBody_seq, runBody_stmt]
    rw [stmt_alloc, follow_pure, hprep, follow_pure, stmt_alloc, follow_pure]
    dsimp only
    rw [hdisc]
    simp only [runBody_seq, runBody_stmt]
    rw [hmerge, hL1]
    simp only [follow]
    rw [collect_implementsOn hx L1 hL1seam]
    simp only [stmt_decode]
    rw [collect_implementsOn implements_pure _ (fun _ _ ↦ trivial), flatMap_relabel_id]
    dsimp only
    rw [collect_implementsOn implements_pure _ (fun _ _ ↦ trivial), flatMap_relabel_id]
    dsimp only
    rw [collect_implementsOn hsp _ hL2seam]
  · -- the mixture, phase by phase
    have hmix1 := merge_phase P ρ hPh hPi c1 (env.recAt m.mout.lo) R hRpos
    rw [mix_flatMap_congr Kernel.split_additive
      (mix_flatMap_congr (Kernel.schedule_additive _) hmix1)]
    funext c'
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append]
    rw [mix_append]
    have hx0 := extract_phase M hM P ρ _ hP hcode (env.synAt syndrome.lo) R
      (mergeConfig c1 (env.recAt m.mout.lo) false R) false
    have hx1 := extract_phase M hM P ρ _ hP hcode (env.synAt syndrome.lo) R
      (mergeConfig c1 (env.recAt m.mout.lo) true R) true
    rw [congrFun (mix_flatMap_congr Kernel.split_additive hx0) c',
      congrFun (mix_flatMap_congr Kernel.split_additive hx1) c']
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [split_phase, split_phase]
    simp only [mix_cons, mix_nil, add_zero]
    rfl

end FormalRV.Compile.Passes.QecSemantics
