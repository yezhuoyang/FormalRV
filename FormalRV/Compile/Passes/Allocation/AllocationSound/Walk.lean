import FormalRV.Compile.Passes.Layout.LayoutCall
import FormalRV.Compile.Passes.Allocation.Allocation

/-!
# The layout rules allocate soundly: the invariant and the walk

The invariant `Good` (every band allocated lies below the cursors), `Live` and `Grows` (the walk
only adds logical-ancilla blocks to the scope); the allocation walk on statements
(`allocPhys_ok`, `useTarget_ok`, and `portTarget_live`: a request's logical-ancilla blocks are
live) and on programs (`allocTrips_range`, trips by an invariant); moving the invariant
(`Good.weaken`, `Good.congr`); the surgery block allocates soundly (`alloc_surgery`); the rules
only move the physical cursor forward (`lays_phys`), and loops allocate soundly when every trip
does (`alloc_trips`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv NExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext VGadget rvDatabase Visible vbinders vbelow vcalls
  visible_bind staticCtx static_visible)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.Passes.Allocation

/-! ## §1. The invariant -/

/-- The logical-ancilla block `b` is allocated and in scope. -/
def Live (L : Ledger) (b : Nat) : Prop := ∃ j ∈ L.logLive, Iv.inside (b, b + 1) j = true

/-- The allocation walk at a layout state: every band allocated lies below the cursors, and
every port the state binds names a logical-ancilla block in scope. -/
structure Good (env : Env) (Γ : LState) (L : Ledger) : Prop where
  phys : ∀ i ∈ L.phys, i.empty = true ∨ i.2 ≤ env.physAt Γ.cur.phys
  log : ∀ i ∈ L.log, i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval Γ.cur.logical
  ports : ∀ s p, PEntry.bound s p ∈ Γ.ports → Live L (env.frame.logical + env.eval p)

/-- The walk only adds logical-ancilla blocks to the scope. -/
def Grows (L L' : Ledger) : Prop := ∀ j ∈ L.logLive, j ∈ L'.logLive

/-- The invariant reads the cursors only through their values. -/
theorem Good.conv {env : Env} {Γ : LState} {c : Cursors} (hc : Cursors.EvalEq env Γ.cur c)
    {L : Ledger} (h : Good env Γ L) : Good env { Γ with cur := c } L :=
  ⟨fun i hi ↦ by
    show i.empty = true ∨ i.2 ≤ env.frame.physical + env.eval c.phys
    rw [← hc.2.1]; exact h.phys i hi,
   fun i hi ↦ by
    show i.empty = true ∨ i.2 ≤ env.frame.logical + env.eval c.logical
    rw [← hc.2.2.1]; exact h.log i hi, h.ports⟩

theorem Grows.refl (L : Ledger) : Grows L L := fun _ h ↦ h

theorem Grows.trans {L L' L'' : Ledger} (h₁ : Grows L L') (h₂ : Grows L' L'') : Grows L L'' :=
  fun j hj ↦ h₂ j (h₁ j hj)

theorem Live.mono {L L' : Ledger} (h : Grows L L') {b : Nat} (hb : Live L b) : Live L' b := by
  obtain ⟨j, hj, hin⟩ := hb
  exact ⟨j, h j hj, hin⟩

/-! ## §2. Statements -/

theorem allocPhys_ok {w : String} {i : Iv} {L : Ledger}
    (h : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ i.1) :
    allocPhys w i L = .ok { L with phys := i :: L.phys, physLive := i :: L.physLive } := by
  unfold allocPhys
  rw [if_pos]
  refine List.all_eq_true.mpr fun j hj ↦ ?_
  rcases h j hj with h1 | h1
  · simp [Iv.apart, h1]
  · simp [Iv.apart, h1]

theorem allocLog_ok {w : String} {i : Iv} {L : Ledger}
    (h : ∀ j ∈ L.log, j.empty = true ∨ j.2 ≤ i.1) :
    allocLog w i L = .ok { L with log := i :: L.log, logLive := i :: L.logLive } := by
  unfold allocLog
  rw [if_pos]
  refine List.all_eq_true.mpr fun j hj ↦ ?_
  rcases h j hj with h1 | h1
  · simp [Iv.apart, h1]
  · simp [Iv.apart, h1]

theorem Iv.inside_self (i : Iv) : Iv.inside i i = true := by simp [Iv.inside]

theorem usePhys_ok {w : String} {i : Iv} {L : Ledger} (h : i ∈ L.physLive) :
    usePhys w i L = .ok L := by
  unfold usePhys
  rw [if_pos (List.any_eq_true.mpr ⟨i, h, Iv.inside_self i⟩)]

theorem useLog_ok {w : String} {i : Iv} {L : Ledger} (h : ∃ j ∈ L.logLive, Iv.inside i j = true) :
    useLog w i L = .ok L := by
  unfold useLog
  rw [if_pos (List.any_eq_true.mpr h)]

/-- Every logical-ancilla block a target names is live. -/
def TargetLive (env : Env) (t : LTarget) (L : Ledger) : Prop :=
  ∀ f ∈ env.target t, f.1 = env.logicalFamily → Live L f.2.1

theorem useTarget_ok {w : String} {env : Env} {t : LTarget} {L : Ledger}
    (h : TargetLive env t L) : useTarget w env t L = .ok L := by
  unfold useTarget
  rw [if_pos]
  refine List.all_eq_true.mpr fun f hf ↦ ?_
  by_cases hfam : f.1 = env.logicalFamily
  · obtain ⟨j, hj, hin⟩ := h f hf hfam
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hfam, not_true_eq_false, false_or]
    exact List.any_eq_true.mpr ⟨j, hj, hin⟩
  · simp [hfam]

theorem TargetLive.mono {env : Env} {t : LTarget} {L L' : Ledger} (h : Grows L L')
    (ht : TargetLive env t L) : TargetLive env t L' :=
  fun f hf hfam ↦ (ht f hf hfam).mono h

theorem plookup_mem {e : IdxExpr} : ∀ {ports : List PEntry} {p : IdxExpr},
    plookup e ports = some p → ∃ s, PEntry.bound s p ∈ ports
  | [], _, h => by cases h
  | .bound s p' :: rest, p, h => by
      simp only [plookup] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨s, List.mem_cons_self ..⟩
      · split at h
        · obtain ⟨s', hs'⟩ := plookup_mem h
          exact ⟨s', List.mem_cons_of_mem _ hs'⟩
        · cases h
  | .barrier _ :: rest, p, h => by
      simp only [plookup] at h
      split at h
      · obtain ⟨s', hs'⟩ := plookup_mem h
        exact ⟨s', List.mem_cons_of_mem _ hs'⟩
      · cases h
  | .mask _ :: rest, p, h => by
      simp only [plookup] at h
      split at h
      · obtain ⟨s', hs'⟩ := plookup_mem h
        exact ⟨s', List.mem_cons_of_mem _ hs'⟩
      · cases h
  | .frozen _ _ :: rest, p, h => by simp [plookup] at h

/-- **A request's logical-ancilla blocks are live**: its data operands are in the data family,
and each port operand is a block the state binds. -/
theorem portTarget_live {fam : String} {env : Env} {Γ : LState} {L : Ledger}
    (hfam : fam ≠ env.logicalFamily) (hlf : env.logicalFamily = "LogicalAncilla")
    (hgood : Good env Γ L) :
    ∀ {ops : List Operand} {t : LTarget}, portTarget fam Γ.ports ops = some t →
      TargetLive env t L
  | [], t, h => by
      simp only [portTarget, Option.some.injEq] at h
      subst h
      intro f hf; simp [Env.target] at hf
  | .data f :: ops, t, h => by
      simp only [portTarget] at h
      split at h
      · rename_i hf
        obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
        intro g hg hgf
        simp only [Env.target, List.map_cons, List.mem_cons] at hg
        rcases hg with rfl | hg
        · exfalso
          simp only [Env.ground] at hgf
          exact hfam (hf ▸ hgf)
        · exact portTarget_live hfam hlf hgood ht' g (by simpa [Env.target] using hg) hgf
      · cases h
  | .port e kind :: ops, t, h => by
      simp only [portTarget] at h
      split at h
      · rename_i patch hp
        obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
        intro g hg hgf
        simp only [Env.target, List.map_cons, List.mem_cons] at hg
        rcases hg with rfl | hg
        · obtain ⟨s, hs⟩ := plookup_mem hp
          have := hgood.ports s patch hs
          simp only [Env.ground, hlf, if_true]
          exact this
        · exact portTarget_live hfam hlf hgood ht' g (by simpa [Env.target] using hg) hgf
      · cases h

/-! ## §3. Walking programs -/

theorem allocBody_seq {call : ACall} {env : Env} {a b : Prog} {L L₁ L₂ : Ledger}
    (ha : allocBody call env a L = .ok L₁) (hb : allocBody call env b L₁ = .ok L₂) :
    allocBody call env (.seq a b) L = .ok L₂ := by
  simp only [allocBody, ha, hb]

theorem allocTrips_append (f : Nat → Ledger → AResult) :
    ∀ (xs ys : List Nat) (L L₁ L₂ : Ledger), allocTrips f xs L = .ok L₁ →
      allocTrips f ys L₁ = .ok L₂ → allocTrips f (xs ++ ys) L = .ok L₂
  | [], ys, L, L₁, L₂, h1, h2 => by simp only [allocTrips] at h1; cases h1; exact h2
  | x :: xs, ys, L, L₁, L₂, h1, h2 => by
      simp only [allocTrips] at h1
      split at h1
      · cases h1
      · rename_i L' hx
        simp only [List.cons_append, allocTrips, hx]
        exact allocTrips_append f xs ys L' L₁ L₂ h1 h2

/-- **Trips by an invariant**: each trip takes the invariant at `j` to `j + 1`. -/
theorem allocTrips_range (f : Nat → Ledger → AResult) (I : Nat → Ledger → Prop) :
    ∀ n, (∀ j, j < n → ∀ L, I j L → ∃ L', f j L = .ok L' ∧ I (j + 1) L') →
      ∀ L, I 0 L → ∃ L', allocTrips f (List.range n) L = .ok L' ∧ I n L'
  | 0, _, L, h0 => ⟨L, rfl, h0⟩
  | n + 1, hstep, L, h0 => by
      obtain ⟨L₁, h1, hI⟩ := allocTrips_range f I n (fun j hj ↦ hstep j (by omega)) L h0
      obtain ⟨L₂, h2, hI₂⟩ := hstep n (by omega) L₁ hI
      refine ⟨L₂, ?_, hI₂⟩
      rw [List.range_succ]
      exact allocTrips_append f _ _ L L₁ L₂ h1 (by simp only [allocTrips, h2])

theorem allocBody_forRange {call : ACall} {env : Env} {v : String} {lo hi : IdxExpr} {b : Prog}
    {L : Ledger} :
    allocBody call env (.forRange v lo hi b) L =
      allocTrips (fun j ↦ allocBody call (env.bind v (env.eval lo + j)) b)
        (List.range (env.eval hi - env.eval lo)) L := rfl

/-! ## §4. Moving the invariant -/

/-- The invariant at later cursors and fewer live ports. -/
theorem Good.weaken {env env' : Env} {Γ Γ' : LState} {L : Ledger} (h : Good env Γ L)
    (hp : env.physAt Γ.cur.phys ≤ env'.physAt Γ'.cur.phys)
    (hl : env.frame.logical + env.eval Γ.cur.logical ≤ env'.frame.logical + env'.eval Γ'.cur.logical)
    (hports : ∀ s p, PEntry.bound s p ∈ Γ'.ports → Live L (env'.frame.logical + env'.eval p)) :
    Good env' Γ' L :=
  ⟨fun i hi ↦ (h.phys i hi).imp id (fun h1 ↦ le_trans h1 hp),
    fun i hi ↦ (h.log i hi).imp id (fun h1 ↦ le_trans h1 hl), hports⟩

/-- The invariant in an environment agreeing on the state's names. -/
theorem Good.congr {env env' : Env} {Γ : LState} {L : Ledger} (h : Good env Γ L)
    (hag : EnvAgreeOn Γ.freeVars env env') : Good env' Γ L := by
  refine h.weaken ?_ ?_ ?_
  · have := hag.eval (e := Γ.cur.phys) (fun x hx ↦ by
      simp only [LState.freeVars, Cursors.freeVars, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
    simp only [Env.physAt, hag.frame, this, le_refl]
  · have := hag.eval (e := Γ.cur.logical) (fun x hx ↦ logical_mem_freeVars hx)
    rw [hag.frame, this]
  · intro s p hs
    have := h.ports s p hs
    have hp : env'.eval p = env.eval p := hag.eval (fun x hx ↦ ports_mem_freeVars
      (List.mem_flatMap.mpr ⟨_, hs, by simp [PEntry.freeVars, hx]⟩))
    rwa [hag.frame, hp]

/-! ## §5. The surgery block -/

theorem ok_bind {α β ε : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem sized_ok {w : String} {b : Bool} {L : Ledger} (h : b = true) : sized w b L = .ok L := by
  simp [sized, h]

theorem allocStmt_merge {env : Env} {t : LTarget} {m : MergedBlock} {L : Ledger}
    (hw1 : width env m.manc = 1) (hw2 : width env m.mcheckAnc = width env m.mout)
    (h1 : physIv env m.manc ∈ L.physLive) (h2 : physIv env m.mcheckAnc ∈ L.physLive)
    (ht : TargetLive env t L) : allocStmt env (.mergeOp t (some m)) L = .ok L := by
  simp only [allocStmt]
  rw [sized_ok (by simp [hw1]), ok_bind, sized_ok (by simp [hw2]), ok_bind, usePhys_ok h1, ok_bind,
    usePhys_ok h2, ok_bind, useTarget_ok ht]

theorem allocStmt_prepPlus {env : Env} {b : Band} {L : Ledger} (hw : width env b = 1)
    (h : physIv env b ∈ L.physLive) : allocStmt env (.prepPlus b) L = .ok L := by
  simp only [allocStmt]
  rw [sized_ok (by simp [hw]), ok_bind, usePhys_ok h]

theorem allocStmt_extract {env : Env} {r : IdxExpr} {site : ExtractSite} {a : Band} {L : Ledger}
    (ha : site.eanc = some a) (hw : width env a = width env site.edst)
    (hfresh : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ (physIv env a).1) :
    allocStmt env (.extract r (some site)) L =
      .ok { L with phys := physIv env a :: L.phys, physLive := physIv env a :: L.physLive } := by
  simp only [allocStmt, ha]
  rw [sized_ok (by simp [hw]), ok_bind, allocPhys_ok hfresh]

theorem width_add_lit (env : Env) (e : IdxExpr) (n : Nat) :
    width env ⟨e, .add e (.lit n)⟩ = n := by
  simp [width, Env.eval_add]

/-- **The surgery block allocates soundly**: its helper, its check ancillas and its extraction
workspace are fresh bands at the physical cursor, sized to the measurements that consume them,
used only after they are allocated; the cursor moves past all three. -/
theorem alloc_surgery (call : ACall) (env : Env) (Γ : LState) (L : Ledger) (π : Protocol)
    (target : LTarget) (wd reserve : IdxExpr) (dst : CSite)
    (hres : env.eval wd ≤ env.eval reserve) (hgood : Good env Γ L)
    (ht : TargetLive env target L) :
    ∃ L', allocBody call env (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
        (Γ.cur.syndrome wd) (Γ.cur.parent π wd)) L = .ok L' ∧
      Good env { cur := Γ.cur.advance π reserve, recs := .bound dst (Γ.cur.selector π) :: Γ.recs
                 ports := Γ.ports, blk := Γ.blk + 1, mirror := Γ.mirror } L' ∧ Grows L L' := by
  set m := Γ.cur.merged π target Γ.blk with hm
  set p := env.physAt Γ.cur.phys with hp
  set R := 2 * π.rounds with hR
  set w := env.eval wd with hw
  have eh : physIv env m.manc = (p, p + 1) := by
    simp [physIv, hm, Cursors.merged, Cursors.helper, Env.physAt, Env.eval_add, hp]; omega
  have ec : physIv env m.mcheckAnc = (p + 1, p + 1 + R) := by
    simp [physIv, hm, Cursors.merged, Cursors.checks, Env.physAt, Env.eval_add, hp, hR]; omega
  have ew : physIv env (Γ.cur.parent π wd) = (p + 1 + R, p + 1 + R + w) := by
    simp [physIv, Cursors.parent, Cursors.checks, Env.physAt, Env.eval_add, hp, hR, hw]; omega
  let L1 : Ledger := { L with phys := (p, p + 1) :: L.phys, physLive := (p, p + 1) :: L.physLive }
  let L2 : Ledger := { L1 with phys := (p + 1, p + 1 + R) :: L1.phys
                               physLive := (p + 1, p + 1 + R) :: L1.physLive }
  let L3 : Ledger := { L2 with phys := (p + 1 + R, p + 1 + R + w) :: L2.phys
                               physLive := (p + 1 + R, p + 1 + R + w) :: L2.physLive }
  have hbelow : ∀ j ∈ L.phys, j.empty = true ∨ j.2 ≤ p := hgood.phys
  have e1 : allocBody call env (.stmt (.alloc .phys m.manc)) L = .ok L1 := by
    simp only [allocBody, allocStmt]
    rw [eh]
    exact allocPhys_ok hbelow
  have e2 : allocBody call env (.stmt (.prepPlus m.manc)) L1 = .ok L1 := by
    simp only [allocBody]
    refine allocStmt_prepPlus (by simp [hm, Cursors.merged, Cursors.helper, width_add_lit]) ?_
    rw [eh]; exact List.mem_cons_self ..
  have e3 : allocBody call env (.stmt (.alloc .phys m.mcheckAnc)) L1 = .ok L2 := by
    simp only [allocBody, allocStmt]
    rw [ec]
    refine allocPhys_ok fun j hj ↦ ?_
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr (le_refl _)
    · exact (hbelow j hj).imp id (fun h ↦ by omega)
  have htL2 : TargetLive env target L2 := ht
  have e4 : allocBody call env (.stmt (.mergeOp target (some m))) L2 = .ok L2 := by
    simp only [allocBody]
    refine allocStmt_merge ?_ ?_ ?_ ?_ htL2
    · simp [hm, Cursors.merged, Cursors.helper, width_add_lit]
    · simp only [hm, Cursors.merged, Cursors.checks, Cursors.outcome]
      simp [width, Env.eval_add]
    · rw [eh]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · rw [ec]; exact List.mem_cons_self ..
  have e5 : allocBody call env (.stmt (.extract (.lit π.rounds)
      (some (extractionSite target m.mname (Γ.cur.syndrome wd) (Γ.cur.parent π wd))))) L2 =
      .ok L3 := by
    simp only [allocBody]
    rw [allocStmt_extract (a := Γ.cur.parent π wd) rfl ?_ ?_, ew]
    · simp [width, extractionSite, Cursors.parent, Cursors.syndrome, Env.eval_add]
    · rw [ew]
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (le_refl _)
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (by show p + 1 ≤ p + 1 + R; omega)
      · exact (hbelow j hj).imp id (fun h ↦ by show j.2 ≤ p + 1 + R; omega)
  have e6 : ∀ (r : IdxExpr) (x : Option (FormalRV.QParamQEC.Syntax.CReg × Band)),
      allocBody call env (.stmt (.decode r x)) L3 = .ok L3 := fun _ _ ↦ rfl
  have e8 : allocBody call env (.stmt (.split (some { sblk := m.mname, yields := target }))) L3 =
      .ok L3 := by
    simp only [allocBody, allocStmt]
    exact useTarget_ok ht
  refine ⟨L3, ?_, ?_, fun j hj ↦ hj⟩
  · unfold surgeryBlock
    exact allocBody_seq (allocBody_seq (allocBody_seq e1 e2) e3)
      (allocBody_seq (allocBody_seq (allocBody_seq (allocBody_seq e4 e5) (e6 _ _)) (e6 _ _)) e8)
  · have hadv : env.physAt (Γ.cur.advance π reserve).phys = p + 1 + R + env.eval reserve := by
      simp [Env.physAt, Cursors.advance, Env.eval_add, hp, hR]; omega
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ hgood.log i hi, fun s q hs ↦ hgood.ports s q hs⟩
    rw [hadv]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by show p + 1 + R + w ≤ _; omega)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by show p + 1 + R ≤ _; omega)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inr (by show p + 1 ≤ _; omega)
    · exact (hbelow i hi).imp id (fun h ↦ by omega)

/-! ## §6. Loops and cursors -/

theorem shift_phys (env : Env) (c W : Cursors) (n : IdxExpr) :
    env.eval (c.shift n W).phys = env.eval c.phys + env.eval n * env.eval W.phys := rfl

theorem phys_mem_freeVars {Γ : LState} {x : String} (h : x ∈ Γ.cur.phys.freeVars []) :
    x ∈ Γ.freeVars := by
  simp only [LState.freeVars, Cursors.freeVars, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

/-- The rules only move the physical cursor forward. -/
theorem lays_phys {fam : String} {π : Protocol} {nchecks : Nat} {sums : String → Option GSum}
    {C : IdxExpr} {F : List Fact} (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fam π nchecks sums C F Γ v q Γ') : env.eval Γ.cur.phys ≤ env.eval Γ'.cur.phys := by
  induction h with
  | skip => exact le_refl _
  | seq _ _ iha ihb => exact le_trans iha ihb
  | measure | measureStore =>
      simp only [Cursors.advance, Env.eval_add]
      omega
  | readout | readoutStore => exact le_refl _
  | fused | fusedH | fusedPair =>
      simp only [LState.afterFused, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂, Cursors.fused₁,
        Cursors.advance, Env.eval_add]
      omega
  | ccz =>
      simp only [LState.afterCcz, cczPlan, Cursors.fused₄, Cursors.fused₃, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | hadamard =>
      simp only [LState.afterHad, Cursors.had₅, Cursors.had₄, Cursors.had₃, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add]
      omega
  | frame => exact le_refl _
  | condFrame | condFrameSrc => exact le_refl _
  | guard _ _ _ ih | guardSrc _ _ _ ih => exact ih
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb => exact le_trans iha ihb
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | forRange =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_phys]
      exact Nat.le_add_right _ _
  | forDown =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_phys]
      exact Nat.le_add_right _ _
  | call =>
      simp only [LState.afterCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | prepare => exact le_refl _
  | rotate =>
      simp only [LState.afterRot, Env.eval_add]
      exact Nat.le_add_right _ _
  | selfCall =>
      simp only [LState.afterSelfCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | conv _ hc ih => exact le_of_le_of_eq ih (hc env).2.1

/-- The invariant after a construct that turns its body's port bindings into barriers. -/
theorem Good.withPorts {env : Env} {Γ₀ Γ₁ : LState} {L₀ L : Ledger} (h₀ : Good env Γ₀ L₀)
    (h₁ : Good env Γ₁ L) (hg : Grows L₀ L) (X : List PEntry) (hX : ∀ s p, PEntry.bound s p ∉ X)
    (recs : List Entry) : Good env { Γ₁ with recs := recs, ports := X ++ Γ₀.ports } L :=
  ⟨h₁.phys, h₁.log, fun s p hs ↦ by
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd hs (hX s p)
    · exact (h₀.ports s p hs).mono hg⟩

theorem not_bound_barriers (W : List IdxExpr) : ∀ s p, PEntry.bound s p ∉ W.map PEntry.barrier := by
  intro s p hs
  obtain ⟨_, _, h⟩ := List.mem_map.mp hs
  cases h

theorem allocTrips_singleton (f : Nat → Ledger → AResult) (x : Nat) (L : Ledger) :
    allocTrips f [x] L = f x L := by
  simp only [allocTrips]
  cases f x L <;> rfl

/-- **Loops allocate soundly** when every trip does: trip `j` starts `j` pitches past the loop's
cursors and ends within one pitch of its start; the loop ends `n` pitches past. -/
theorem alloc_trips (env : Env) (Γ Γt Γb Γ' : LState) (envj : Nat → Env)
    (f : Nat → Ledger → AResult) (n wp wl : Nat)
    (hframe : ∀ j, (envj j).frame = env.frame)
    (htp : ∀ j, (envj j).eval Γt.cur.phys = env.eval Γ.cur.phys + j * wp)
    (htl : ∀ j, (envj j).eval Γt.cur.logical = env.eval Γ.cur.logical + j * wl)
    (hbp : ∀ j, j < n → (envj j).eval Γb.cur.phys ≤ (envj j).eval Γt.cur.phys + wp)
    (hbl : ∀ j, j < n → (envj j).eval Γb.cur.logical ≤ (envj j).eval Γt.cur.logical + wl)
    (hep : env.eval Γ'.cur.phys = env.eval Γ.cur.phys + n * wp)
    (hel : env.eval Γ'.cur.logical = env.eval Γ.cur.logical + n * wl)
    (htports : ∀ j s p, PEntry.bound s p ∈ Γt.ports →
      PEntry.bound s p ∈ Γ.ports ∧ (envj j).eval p = env.eval p)
    (h'ports : ∀ s p, PEntry.bound s p ∈ Γ'.ports → PEntry.bound s p ∈ Γ.ports)
    (hstep : ∀ j, j < n → ∀ L, Good (envj j) Γt L →
      ∃ L', f j L = .ok L' ∧ Good (envj j) Γb L' ∧ Grows L L')
    (L₀ : Ledger) (hgood : Good env Γ L₀) :
    ∃ L', allocTrips f (List.range n) L₀ = .ok L' ∧ Good env Γ' L' ∧ Grows L₀ L' := by
  have hlive : ∀ L, Grows L₀ L → ∀ j s p, PEntry.bound s p ∈ Γt.ports →
      Live L ((envj j).frame.logical + (envj j).eval p) := by
    intro L hg j s p hs
    obtain ⟨hs', hp⟩ := htports j s p hs
    rw [hframe, hp]
    exact (hgood.ports s p hs').mono hg
  obtain ⟨L', hrun, hI, hg⟩ := allocTrips_range f
    (fun j L ↦ Good (envj j) Γt L ∧ Grows L₀ L) n
    (fun j hj L hL ↦ by
      obtain ⟨L', hf, hb, hg'⟩ := hstep j hj L hL.1
      refine ⟨L', hf, hb.weaken ?_ ?_ (hlive L' (hL.2.trans hg') (j + 1)), hL.2.trans hg'⟩
      · have h1 := hbp j hj
        simp only [Env.physAt, hframe]
        rw [htp] at h1 ⊢
        rw [Nat.succ_mul]
        omega
      · have h1 := hbl j hj
        rw [hframe, hframe, htl (j + 1)]
        rw [htl] at h1
        rw [Nat.succ_mul]
        omega)
    L₀ ⟨hgood.weaken (by simp only [Env.physAt, hframe, htp, Nat.zero_mul, Nat.add_zero, le_refl])
      (by rw [hframe, htl, Nat.zero_mul, Nat.add_zero]) (hlive L₀ (Grows.refl _) 0), Grows.refl _⟩
  refine ⟨L', hrun, hI.weaken ?_ ?_ ?_, hg⟩
  · simp only [Env.physAt, hframe, htp, hep, le_refl]
  · rw [hframe, htl, hel]
  · intro s p hs
    exact (hgood.ports s p (h'ports s p hs)).mono hg

end FormalRV.Compile.Passes.Layout
