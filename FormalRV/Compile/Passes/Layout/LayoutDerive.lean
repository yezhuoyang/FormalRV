import FormalRV.Compile.Passes.Layout.LayoutSim
import FormalRV.Compile.Passes.Layout.LayoutPitch

/-!
# L5 as a function: `derive` computes a derivation of the rules

`derive fam π nchecks sums Γ n v` lays out the VQEC program `v` from the layout state `Γ` and
returns the emitted program, the final state and the next fresh-name counter.  It makes the
choices the rules leave open the way R1 makes them, so that its output agrees with R1's printed
output after conversion (`Conv.conv`):

* a measurement's syndrome width is R1's parent count `Σᵢ Πⱼ<ᵢ (1 − [pᵢ = pⱼ])` times the
  per-block width, and its reservation is the width when that count is a literal, else the
  width of every factor in a distinct block (`Local_plan.measurement_protocol`);
* a parameter branch's bracket is R1's (`Gexpr.of_gpred`); a bracket that normalises to a
  literal selects one arm; otherwise the arms go in loops over `rv_g⟨n⟩` and `rv_e⟨n⟩`;
* a loop's pitch is the body's own usage, laid out once from the loop's entry cursors, bounded
  over the binder's range when it mentions the binder (R1's `slot_width`, `LayoutPitch`); a
  descending loop's counter is `rv_d⟨n⟩`;
* a preparation takes its blocks at the logical-ancilla cursor (`Local_plan.preparation`), and a
  port operand resolves through the port bindings (`anc_lookup`);
* a measurement into a register kept in the source record register (`Γ.mirror`) stores its
  outcome, and a conditional frame or runtime guard reading a kept register reads its cell
  before any lookup (R1's `read_record`); a read of any other register resolves by lookup;
* the name counter `n` is threaded as `Lower_layout.lower` threads it.

Every side condition of the rules is checked, and `derive_sound` proves that every result is
a derivation.  The choices affect only whether `derive` succeeds and whether its output
converts to R1's; soundness never depends on them.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParam.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Core.Symbolic (NExpr Poly)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase
  toffPorts toffRecords toffVLeaves toffV leavesV)
open FormalRV.Compile.Passes.QecSemantics (surgeryBlock parentBlocks Env)
open FormalRV.Compile.Passes.Conv (ce eval_ce)

/-! ## §1. Counting distinct parent blocks -/

/-- The number of list elements not seen before, from left to right. -/
def firstCount {α : Type*} [BEq α] : List α → List α → Nat
  | _, [] => 0
  | S, r :: R => (if S.contains r then 0 else 1) + firstCount (r :: S) R

theorem firstCount_le {α : Type*} [BEq α] : ∀ (S R : List α), firstCount S R ≤ R.length
  | _, [] => le_refl _
  | S, r :: R => by
      have := firstCount_le (r :: S) R
      simp only [firstCount, List.length_cons]
      split <;> omega

theorem firstCount_eq {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (S R : List α), firstCount S R = (R.filter (fun x ↦ !S.contains x)).eraseDups.length
  | _, [] => rfl
  | S, r :: R => by
      simp only [firstCount]
      rw [firstCount_eq (r :: S) R]
      by_cases hr : S.contains r = true
      · have hrm : r ∈ S := by simpa using hr
        rw [ite_eq_left hr, Nat.zero_add, List.filter_cons, ite_eq_right (by simp [hrm])]
        congr 2
        apply List.filter_congr
        intro x _
        by_cases hx : x = r
        · subst hx; simp [hrm]
        · simp [hx]
      · rw [ite_eq_right hr, List.filter_cons, ite_eq_left (by simpa using hr), List.eraseDups_cons,
          List.length_cons, List.filter_filter, Nat.add_comm]
        congr 3
        apply List.filter_congr
        intro x _
        simp only [List.contains_cons, Bool.not_or]

/-- The key of a factor's parent block at a parameter point. -/
def blockKey (env : Env) (f : LFactor) : String × Nat := ((env.ground f).1, (env.ground f).2.1)

theorem blockKey_eq (env : Env) (f g : LFactor) :
    blockKey env f = blockKey env g ↔ f.lfam = g.lfam ∧ env.eval f.patch = env.eval g.patch := by
  simp only [blockKey, Env.ground, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1] at h2
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h1, h2]⟩

theorem parentBlocks_length (env : Env) (t : LTarget) :
    (parentBlocks (env.target t)).length = firstCount [] (t.map (blockKey env)) := by
  rw [firstCount_eq]
  have hf : (t.map (blockKey env)).filter (fun x ↦ !([] : List (String × Nat)).contains x) =
      t.map (blockKey env) := by simp
  rw [hf]
  simp only [parentBlocks, Env.target, List.map_map]
  rfl

/-- R1's `idx_equal`: `1` iff the two indices are equal. -/
def eqE (a b : IdxExpr) : IdxExpr := .sub (.lit 1) (.add (.sub a b) (.sub b a))

theorem eval_eqE (env : Env) (a b : IdxExpr) :
    env.eval (eqE a b) = if env.eval a = env.eval b then 1 else 0 := by
  simp only [eqE, Env.eval_sub, Env.eval_add, Env.eval_lit]
  split_ifs <;> omega

def firstStep (f : LFactor) (a : IdxExpr) (g : LFactor) : IdxExpr :=
  if f.lfam = g.lfam then .mul a (.sub (.lit 1) (eqE f.patch g.patch)) else a

/-- `1` iff `f` names a block no factor of `seen` names (R1's `first`). -/
def firstE (f : LFactor) (seen : List LFactor) : IdxExpr := seen.foldl (firstStep f) (.lit 1)

def countE : List LFactor → LTarget → IdxExpr → IdxExpr
  | _, [], acc => acc
  | seen, f :: rest, acc => countE (f :: seen) rest (.add acc (firstE f seen))

/-- R1's parent count (`distinct_block_slots`). -/
def parentsE (t : LTarget) : IdxExpr := countE [] t (.lit 0)

theorem eval_foldl_firstStep (env : Env) (f : LFactor) : ∀ (seen : List LFactor) (a : IdxExpr),
    env.eval (seen.foldl (firstStep f) a) =
      if (seen.map (blockKey env)).contains (blockKey env f) then 0 else env.eval a
  | [], a => rfl
  | g :: gs, a => by
      rw [List.foldl_cons, eval_foldl_firstStep env f gs, List.map_cons, List.contains_cons]
      have hstep : env.eval (firstStep f a g) =
          if blockKey env f = blockKey env g then 0 else env.eval a := by
        simp only [firstStep]
        split_ifs with h1 h2 h2
        · rw [Env.eval_mul, Env.eval_sub, Env.eval_lit, eval_eqE,
            ite_eq_left ((blockKey_eq env f g).mp h2).2]
          simp
        · rw [Env.eval_mul, Env.eval_sub, Env.eval_lit, eval_eqE, ite_eq_right (fun h ↦
            h2 ((blockKey_eq env f g).mpr ⟨h1, h⟩))]
          simp
        · exact absurd ((blockKey_eq env f g).mp h2).1 h1
        · rfl
      rw [hstep]
      by_cases hg : blockKey env f = blockKey env g
      · simp [hg]
      · have : (blockKey env f == blockKey env g) = false := by simpa using hg
        simp [this, hg]

theorem eval_countE (env : Env) : ∀ (seen rest : List LFactor) (acc : IdxExpr),
    env.eval (countE seen rest acc) =
      env.eval acc + firstCount (seen.map (blockKey env)) (rest.map (blockKey env))
  | _, [], acc => by simp [countE, firstCount]
  | seen, f :: rest, acc => by
      rw [countE, eval_countE env (f :: seen) rest, Env.eval_add, firstE,
        eval_foldl_firstStep, List.map_cons, List.map_cons, firstCount]
      split <;> simp [Env.eval_lit]; omega

theorem eval_parentsE (env : Env) (t : LTarget) :
    env.eval (parentsE t) = (parentBlocks (env.target t)).length := by
  rw [parentsE, eval_countE, parentBlocks_length]
  simp

/-- The syndrome width of a measurement: parent blocks times rounds times checks. -/
def widthE (π : Protocol) (nchecks : Nat) (t : LTarget) : IdxExpr :=
  .mul (parentsE t) (.lit (π.rounds * nchecks))

/-- The reservation: the width when the parent count is a literal, else every factor's. -/
def reserveE (π : Protocol) (nchecks : Nat) (t : LTarget) : IdxExpr :=
  match ce (parentsE t) with
  | .lit _ => widthE π nchecks t
  | _ => .lit (t.length * (π.rounds * nchecks))

theorem widthE_eval (π : Protocol) (nchecks : Nat) (t : LTarget) (env : Env) :
    env.eval (widthE π nchecks t) =
    π.rounds * ((parentBlocks (env.target t)).length * nchecks) := by
  rw [widthE, Env.eval_mul, eval_parentsE, Env.eval_lit]
  ring

theorem widthE_le_reserveE (π : Protocol) (nchecks : Nat) (t : LTarget) (env : Env) :
    env.eval (widthE π nchecks t) ≤ env.eval (reserveE π nchecks t) := by
  unfold reserveE
  split
  · exact le_refl _
  · rw [widthE, Env.eval_mul, eval_parentsE, Env.eval_lit, Env.eval_lit, parentBlocks_length]
    apply Nat.mul_le_mul_right
    have := firstCount_le [] (t.map (blockKey env))
    simpa using this

/-! ## §2. R1's bracket of a predicate -/

/-- `Gexpr.of_gpred`, spelled as R1 spells it (`ltE`, `notE` and `eqBracket` are
`LayoutPitch`'s). -/
def bracket : GPred → IdxExpr
  | .isZero e => eqBracket e (.lit 0)
  | .nonzero e => ltE (.lit 0) e
  | .testBit c k => .mod (.div c (.pow (.lit 2) k)) (.lit 2)

theorem bracket_eval (p : GPred) (σ : VarEnv) (aenv : ArrEnv) :
    (bracket p).eval σ aenv = if p.eval σ aenv then 1 else 0 := by
  cases p with
  | isZero e =>
      simp only [bracket, eqBracket, notE, ltE, NExpr.eval, GPred.eval]
      by_cases h : e.eval σ aenv = 0 <;> simp [h]; omega
  | nonzero e =>
      simp only [bracket, ltE, NExpr.eval, GPred.eval]
      by_cases h : e.eval σ aenv = 0 <;> simp [h]; omega
  | testBit c k =>
      simp only [bracket, NExpr.eval, GPred.eval, Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.mod_lt (c.eval σ aenv / 2 ^ k.eval σ aenv) (by decide : 2 > 0)
      by_cases h : c.eval σ aenv / 2 ^ k.eval σ aenv % 2 = 1
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]
        omega

/-! ## §3. The layout function -/

def cCursors (c : Cursors) : Cursors := ⟨ce c.syn, ce c.phys, ce c.logical, ce c.records⟩

/-- Two expressions have one value at every point, by the normal forms of their canonical
forms: a trip's raw stop cursors and a canonical pitch can differ on clamp atoms otherwise. -/
def sameValue (a b : IdxExpr) : Bool :=
  decide (FormalRV.Core.Symbolic.norm (ce a) = FormalRV.Core.Symbolic.norm (ce b))

/-- The stop cursors lie exactly one pitch past the start, by normal forms. -/
def pitchOK (start stop W : Cursors) : Bool :=
  sameValue stop.syn (.add start.syn W.syn) && sameValue stop.phys (.add start.phys W.phys) &&
    sameValue stop.logical (.add start.logical W.logical) &&
    sameValue stop.records (.add start.records W.records)


/-- A layout result: the emitted program, the final state, the next name counter. -/
abbrev Out := Option (Prog × LState × Nat)

/-- A sub-program's layout, as a function of the facts, its start state and counter. -/
abbrev Rec := List Fact → LState → Nat → Out

variable (fam : String) (π : Protocol) (nchecks : Nat) (sums : String → Option GSum)
  (C : IdxExpr)

/-- A sequence: the second part is laid out from the first's final state with its cursors in
canonical form, so the cursor expressions of a long body stay the size of their normal forms. -/
def deriveSeq (ra rb : Rec) (F : List Fact) (Γ : LState) (n : Nat) : Out :=
  match ra F Γ n with
  | none => none
  | some (qa, Γ₁, n₁) =>
      match rb F { Γ₁ with cur := cCursors Γ₁.cur } n₁ with
      | none => none
      | some (qb, Γ₂, n₂) => some (.seq qa qb, Γ₂, n₂)

def deriveBase (F : List Fact) (Γ : LState) (n : Nat) : VLeaf → Out
  | .measure ops dst =>
      match portTarget fam Γ.ports ops with
      | none => none
      | some target =>
          if opsFree ops && srcFree dst.idx then
            some (if dst.reg ∈ Γ.mirror then
                .seq (surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
                    (Γ.cur.syndrome (widthE π nchecks target))
                    (Γ.cur.parent π (widthE π nchecks target)))
                  (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector π) 0)))
              else surgeryBlock target (Γ.cur.merged π target Γ.blk) (.lit π.rounds)
                (Γ.cur.syndrome (widthE π nchecks target))
                (Γ.cur.parent π (widthE π nchecks target)),
              { cur := Γ.cur.advance π (reserveE π nchecks target)
                recs := .bound dst (Γ.cur.selector π) :: Γ.recs, ports := Γ.ports
                blk := Γ.blk + 1, mirror := Γ.mirror }, n)
          else none
  | .frame ops =>
      match portTarget fam Γ.ports ops with
      | none => none
      | some target => if opsFree ops then some (.stmt (.frame target), Γ, n) else none
  | .condFrame s ops =>
      match portTarget fam Γ.ports ops with
      | none => none
      | some target =>
          if opsFree ops && srcFree s.idx then
            if s.reg ∈ Γ.mirror then some (.stmt (.condFrame [.src s.reg s.idx] target), Γ, n)
            else
              match lookup F s Γ.recs with
              | none => none
              | some band => some (.stmt (.condFrame [.bits .cRec band 0] target), Γ, n)
          else none
  | .prepare sp slot =>
      if srcFree slot then
        some (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
          (.stmt (prepStmt sp (Γ.cur.prepBand sp))), Γ.afterPrep sp slot, n)
      else none
  | .rotate ng ops exp magic al ah cl ch =>
      match portTarget fam Γ.ports ops with
      | none => none
      | some target =>
          if opsFree ops && srcFree exp then
            some (.stmt (.ppmRot (Γ.cur.rotSpec π ng target exp magic al ah cl ch)),
              Γ.afterRot ah ch, n)
          else none
  | .readout e kind dst =>
      match portTarget fam Γ.ports [.port e kind], π.readout kind with
      | some [f], some w =>
          if srcFree e && srcFree dst.idx && decide (0 < w) then
            some (if dst.reg ∈ Γ.mirror then
                .seq (readoutBlock f (Γ.cur.readoutBand w))
                  (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0)))
              else readoutBlock f (Γ.cur.readoutBand w),
              Γ.afterReadout dst e w, n)
          else none
      | _, _ => none
  | .fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      match π.readout .z with
      | none => none
      | some w =>
          if decide (c.lfam = fam) && decide (t.lfam = fam) &&
              opsFree [.data c, .data t, .port a₀ .z, .port a₁ .z, .port a₂ .z] &&
              [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ srcFree r.idx) &&
              (sdistinct r₀ r₁ && sdistinct r₂ r₃ && sdistinct r₄ r₅) &&
              (pdistinct a₀ a₁ && pdistinct a₀ a₂ && pdistinct a₁ a₂) &&
              decide (c.lkind = .z ∧ t.lkind = (match g with | .cx => .x | .cz => .z)) &&
              decide (0 < w) &&
              [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) then
            let t₁ : LTarget := [c, ancillaFactor Γ.cur.logical .z]
            let t₂ : LTarget := [ancillaFactor Γ.cur.logical .x, t]
            some (fusedBlock π c [t] Γ.cur Γ.blk (widthE π nchecks t₁) (reserveE π nchecks t₁)
                (widthE π nchecks t₂) (reserveE π nchecks t₂) w,
              Γ.afterFused π (reserveE π nchecks t₁) (reserveE π nchecks t₂) w [a₀, a₁, a₂]
                [r₀, r₁, r₂, r₃, r₄, r₅], n)
          else none
  | .fusedH c t h₁ p h₂ =>
      match π.readout .z with
      | none => none
      | some w =>
          if decide (c.lfam = fam) && decide (t.lfam = fam) && opsFree [.data c, .data t] &&
              (h₁.ports ++ p.ports ++ h₂.ports).all srcFree &&
              (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ srcFree r.idx) &&
              [h₁, p, h₂].all (fun h ↦
                sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) &&
              [h₁, p, h₂].all (fun h ↦
                pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) &&
              decide (c.lkind = .z ∧ t.lkind = .z) && decide (0 < w) &&
              (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ !Γ.mirror.contains r.reg) then
            let t₁ : LTarget := [c, ancillaFactor Γ.cur.logical .z]
            let t₂ : LTarget := [ancillaFactor Γ.cur.logical .x, t]
            some (fusedBlock π c [t] Γ.cur Γ.blk (widthE π nchecks t₁) (reserveE π nchecks t₁)
                (widthE π nchecks t₂) (reserveE π nchecks t₂) w,
              Γ.afterFused π (reserveE π nchecks t₁) (reserveE π nchecks t₂) w
                (h₁.ports ++ p.ports ++ h₂.ports) (h₁.records ++ p.records ++ h₂.records), n)
          else none
  | .fusedPair c t u p a₃ r₆ r₇ =>
      match π.readout .z with
      | none => none
      | some w =>
          if decide (c.lfam = fam) && decide (t.lfam = fam) && decide (u.lfam = fam) &&
              opsFree [.data c, .data t, .data u] && (p.ports ++ [a₃]).all srcFree &&
              (p.records ++ [r₆, r₇]).all (fun r ↦ srcFree r.idx) &&
              (sdistinct p.r₀ p.r₁ && sdistinct p.r₂ p.r₃ && sdistinct p.r₄ p.r₅ &&
                sdistinct r₆ r₇) &&
              decide (c.lkind = .z ∧ t.lkind = .x ∧ u.lkind = .x) && decide (0 < w) &&
              (p.records ++ [r₆, r₇]).all (fun r ↦ !Γ.mirror.contains r.reg) then
            let t₁ : LTarget := [c, ancillaFactor Γ.cur.logical .z]
            let t₂ : LTarget := [ancillaFactor Γ.cur.logical .x, t, u]
            some (fusedBlock π c [t, u] Γ.cur Γ.blk (widthE π nchecks t₁) (reserveE π nchecks t₁)
                (widthE π nchecks t₂) (reserveE π nchecks t₂) w,
              Γ.afterFused π (reserveE π nchecks t₁) (reserveE π nchecks t₂) w
                (p.ports ++ [a₃]) (p.records ++ [r₆, r₇]), n)
          else none
  | .ccz a b c us ns =>
      match π.readout .x with
      | none => none
      | some wx =>
          match π.readout .z with
          | none => none
          | some wz =>
              if decide (a.lfam = fam) && decide (b.lfam = fam) && decide (c.lfam = fam) &&
                  opsFree [.data a, .data b, .data c] && (cczPorts us ns).all srcFree &&
                  (cczRecords us ns).all (fun r ↦ srcFree r.idx) &&
                  sdistinctAll (cczRecords us ns) &&
                  decide (a.lkind = .z ∧ b.lkind = .z ∧ (c.lkind = .z ∨ c.lkind = .x)) &&
                  decide (us.length = 7 ∧ ns.length = 3) && decide (0 < wx) && decide (0 < wz) &&
                  (cczRecords us ns).all (fun r ↦ !Γ.mirror.contains r.reg) then
                let wd : LTarget → IdxExpr × IdxExpr :=
                  fun t ↦ (widthE π nchecks t, reserveE π nchecks t)
                some ((cczPlan π wd a b c Γ.cur Γ.blk wx wz).1,
                  Γ.afterCcz π wd a b c wx wz (cczPorts us ns) (cczRecords us ns), n)
              else none
  | .hadamard q _ h =>
      match π.readout .z with
      | none => none
      | some w =>
          if decide (q.lfam = fam) && opsFree [.data q] && h.ports.all srcFree &&
              h.records.all (fun r ↦ srcFree r.idx) &&
              (sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) &&
              (pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) &&
              decide (q.lkind = .z) && decide (0 < w) &&
              h.records.all (fun r ↦ !Γ.mirror.contains r.reg) then
            let t₁ : LTarget := [q.asX, ancillaFactor Γ.cur.logical .z]
            let t₂ : LTarget := [q]
            let t₃ : LTarget := [ancillaFactor Γ.cur.logical .x, q.asX]
            some (hadBlock π q Γ.cur Γ.blk (widthE π nchecks t₁) (reserveE π nchecks t₁)
                (widthE π nchecks t₂) (reserveE π nchecks t₂) (widthE π nchecks t₃)
                (reserveE π nchecks t₃) w,
              Γ.afterHad π (reserveE π nchecks t₁) (reserveE π nchecks t₂) (reserveE π nchecks t₃)
                w h.ports h.records, n)
          else none
  | .toffoli _ _ _ _ _ _ _ _ _ => none

/-- Leaves in sequence, laid out as `derive` lays out `leavesV`. -/
def deriveLeaves : List VLeaf → Rec
  | [] => fun _ Γ n ↦ some (.skip, Γ, n)
  | l :: ls => deriveSeq (fun F Γ n ↦ deriveBase fam π nchecks F Γ n l) (deriveLeaves ls)

/-- A-Toffoli: ppmc’s `CCX` pattern fused, laid out as its program `toffV` with the quarters'
ports the protocol reads out read out (`Readout.toffVR`); afterwards the pattern’s records are
barriers and its ports masks. -/
def deriveToff (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) (F : List Fact) (Γ : LState) (n : Nat) :
    Out :=
  if decide (a.lfam = fam) && decide (b.lfam = fam) && decide (t.lfam = fam) &&
      opsFree [.data a, .data b, .data t] && (toffPorts pre x₁ us ns x₂ post).all srcFree &&
      (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ srcFree r.idx) &&
      sdistinctAll (toffRecords pre x₁ us ns x₂ post) &&
      decide (a.lkind = .z ∧ b.lkind = .z ∧ t.lkind = .z) &&
      decide (us.length = 7 ∧ ns.length = 3) &&
      (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ !Γ.mirror.contains r.reg) then
    match deriveLeaves fam π nchecks
        (Readout.readoutLeaves π.eligible.readout [] (toffVLeaves a b t pre x₁ us ns x₂ post)) F
        Γ n with
    | none => none
    | some (q, Γ₁, n₁) =>
        some (q, { Γ₁ with recs := (toffRecords pre x₁ us ns x₂ post).map .barrier ++ Γ.recs,
                            ports := (toffPorts pre x₁ us ns x₂ post).map .mask ++ Γ.ports }, n₁)
  else none

def deriveLeaf (F : List Fact) (Γ : LState) (n : Nat) : VLeaf → Out
  | .toffoli a b t pre x₁ us ns x₂ post => deriveToff fam π nchecks a b t pre x₁ us ns x₂ post F Γ n
  | l => deriveBase fam π nchecks F Γ n l

def deriveGuard (s : CSite) (b : VProg) (rb : Rec) (F : List Fact) (Γ : LState) (n : Nat) : Out :=
  if srcFree s.idx then
    if s.reg ∈ Γ.mirror then
      match rb F Γ n with
      | none => none
      | some (q, Γ₁, n₁) =>
          some (.guard [.src s.reg s.idx] q,
            ⟨Γ₁.cur, (written sums b).map .barrier ++ Γ.recs,
              pmasks sums b ++ Γ.ports, Γ₁.blk, Γ₁.mirror⟩, n₁)
    else
      match lookup F s Γ.recs with
      | none => none
      | some band =>
          match rb F Γ n with
          | none => none
          | some (q, Γ₁, n₁) =>
              some (.guard [.bits .cRec band 0] q,
                ⟨Γ₁.cur, (written sums b).map .barrier ++ Γ.recs,
                  pmasks sums b ++ Γ.ports, Γ₁.blk, Γ₁.mirror⟩, n₁)
  else none

/-- A parameter branch whose bracket is not a literal: two one-trip loops; each arm knows its
bracket is nonzero. -/
def deriveBranch (p : GPred) (a b : VProg) (ra rb : Rec) (F : List Fact) (Γ : LState)
    (n : Nat) : Out :=
  let gv := "rv_g" ++ toString n
  let ev := "rv_e" ++ toString n
  if srcFree (bracket p) && reserved gv && reserved ev && !Γ.freeVars.contains gv &&
      !(factsFV F).contains gv && !(factsFV F).contains ev &&
      !(C.freeVars []).contains gv && !(C.freeVars []).contains ev then
    match ra (.nz (bracket p) :: F) Γ (n + 1) with
    | none => none
    | some (qa, Γ₁, n₁) =>
        if !(⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ : LState).freeVars.contains ev &&
            !Γ₁.cur.freeVars.contains gv then
          match rb (.nz (.sub (.lit 1) (bracket p)) :: F)
            ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩ n₁ with
          | none => none
          | some (qb, Γ₂, n₂) =>
              if !Γ₂.cur.freeVars.contains ev then
                some (.seq (.forRange gv (.lit 0) (bracket p) qa)
                    (.forRange ev (.lit 0) (.sub (.lit 1) (bracket p)) qb),
                  ⟨Γ₂.cur, (written sums a ++ written sums b).map .barrier ++ Γ.recs,
                    (pmasks sums a ++ pmasks sums b) ++ Γ.ports, Γ₂.blk, Γ₂.mirror⟩, n₂)
              else none
        else none
  else none

def deriveIte (p : GPred) (a b : VProg) (ra rb : Rec) (F : List Fact) (Γ : LState) (n : Nat) :
    Out :=
  if ce (bracket p) = .lit 1 then ra F Γ n
  else if ce (bracket p) = .lit 0 then rb F Γ n
  else deriveBranch sums C p a b ra rb F Γ n

/-- The cursors' advance from `start` to `stop`. -/
def Cursors.since (stop start : Cursors) : Cursors :=
  ⟨.sub stop.syn start.syn, .sub stop.phys start.phys, .sub stop.logical start.logical,
    .sub stop.records start.records⟩

/-- The width of a loop trip: the body laid out once from the loop's entry cursors, as the
advance of the cursors.  Laying it out from the entry rather than from zero keeps a port bound
before the loop below the trip's fresh blocks, as it is in every trip; R1 gets the same
separation from the ports' loop depths (`separate_logical_scopes`). -/
def pitchOf (b : VProg) (rb : Rec) (F : List Fact) (Γ : LState) (n : Nat) : Option Cursors :=
  match rb F ⟨Γ.cur, (written sums b).map .barrier ++ Γ.recs,
      (pwritten sums b).map .barrier ++ Γ.ports, Γ.blk, Γ.mirror⟩ n with
  | none => none
  | some (_, Γt, _) => some (cCursors (Γt.cur.since Γ.cur))

/-- The records a loop over `v` may export, from a trip laid out to `stop`: per register, the
first slot the body writes symbolically, with the band the trip ends binding it to, over the
reserved binder `rv_x⟨n⟩` (R1's `lift_exports`).  `exportOK` checks each. -/
def exportsOf (b : VProg) (v : String) (stop : LState) (n : Nat) : List Export :=
  let x := "rv_x" ++ toString n
  let cand (r : FormalRV.QParamPPM.CReg) : Option Export :=
    match (written sums b).find? (fun w ↦ w.reg == r && !(w.idx matches .lit _)) with
    | none => none
    | some w =>
        match lookup [] w stop.recs with
        | none => none
        | some band => some ⟨⟨w.idx.subst [(v, .var x)], r⟩, x,
            ⟨band.lo.subst [(v, .var x)], band.hi.subst [(v, .var x)]⟩⟩
  [cand .c, cand .m].filterMap id

/-- An ascending loop from a layout `res` of its trip with exports `ex`, after the checks. -/
def finishFor (v : String) (lo hi : IdxExpr) (b : VProg) (Γ : LState) (w W : Cursors)
    (ex : List Export) : Out → Out
  | none => none
  | some (qb, Γb, n₁) =>
      if pitchOK (Γ.trip sums b (.sub (.var v) lo) W).cur Γb.cur w &&
          ex.all (fun e ↦ exportOK sums b v (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v))
          Γb e) && decide ((ex.map (·.site.reg)).Nodup) then
        some (.forRange v lo hi qb,
          Γ.afterLoopX sums b (.sub hi lo) W Γb.blk (ex.map (·.entry lo hi) ++
            lastIf (atLeastOnce lo hi) v (.sub hi (.lit 1))
              (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) Γb), n₁)
      else none

/-- The exports a trip laid out without exports to `Γb` offers, each checked against that
layout. -/
def exportCands (v : String) (lo : IdxExpr) (b : VProg) (Γ : LState) (W : Cursors) (Γb : LState)
    (n : Nat) : List Export :=
  (exportsOf sums b v Γb n).filter fun e ↦
    exportOK sums b v (Γ.tripX sums b (.sub (.var v) lo) W (famTrip [] lo v)) Γb e

/-- The loop from its trip laid out without exports (`qb`, `Γb`, `n₁`): with the exports that
layout offers when a second layout with them passes every check, else without exports. -/
def deriveForBoth (v : String) (lo hi : IdxExpr) (b : VProg) (rb : Rec) (F : List Fact)
    (Γ : LState) (n : Nat) (w W : Cursors) (qb : Prog) (Γb : LState) (n₁ : Nat) : Out :=
  if (exportCands sums v lo b Γ W Γb n).isEmpty then
    finishFor sums v lo hi b Γ w W [] (some (qb, Γb, n₁))
  else
    match finishFor sums v lo hi b Γ w W (exportCands sums v lo b Γ W Γb n)
        (rb (.range v lo hi :: F)
          (Γ.tripX sums b (.sub (.var v) lo) W (famTrip (exportCands sums v lo b Γ W Γb n) lo v))
          n) with
    | some r => some r
    | none => finishFor sums v lo hi b Γ w W [] (some (qb, Γb, n₁))

def deriveFor (v : String) (lo hi : IdxExpr) (b : VProg) (rb : Rec) (F : List Fact) (Γ : LState)
    (n : Nat) : Out :=
  if srcFree lo && srcFree hi && v != rvDatabase && !Γ.freeVars.contains v &&
      !(lo.freeVars []).contains v && !(hi.freeVars []).contains v &&
      !(factsFV F).contains v && !(C.freeVars []).contains v then
    match pitchOf sums b rb (.range v lo hi :: F) Γ n with
    | none => none
    | some w =>
        match boundCursors v lo hi w with
        | none => none
        | some W =>
            if !W.freeVars.contains v then
              match rb (.range v lo hi :: F) (Γ.tripX sums b (.sub (.var v) lo) W (famTrip [] lo v))
                n with
              | none => none
              | some (qb, Γb, n₁) => deriveForBoth sums v lo hi b rb F Γ n w W qb Γb n₁
            else none
  else none

def deriveDown (v : String) (hi : IdxExpr) (b : VProg) (rb : Rec) (F : List Fact) (Γ : LState)
    (n : Nat) : Out :=
  let kv := "rv_d" ++ toString n
  if srcFree hi && v != rvDatabase && reserved kv && !(hi.freeVars []).contains kv &&
      !(hi.freeVars []).contains v && v != kv && !Γ.freeVars.contains v &&
      !Γ.freeVars.contains kv && !(factsFV F).contains v && !(factsFV F).contains kv &&
      !(C.freeVars []).contains v && !(C.freeVars []).contains kv then
    match pitchOf sums b rb (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F) Γ (n + 1) with
    | none => none
    | some w =>
        match boundCursors v (.lit 0) hi w with
        | none => none
        | some W =>
            if !W.freeVars.contains v && !W.freeVars.contains kv then
              match rb (.range kv (.lit 0) hi :: .range v (.lit 0) hi :: F)
                (Γ.trip sums b (.var kv) W) (n + 1) with
              | none => none
              | some (qb, Γb, n₁) =>
                  if pitchOK (Γ.trip sums b (.var kv) W).cur Γb.cur w then
                    some (.forRange kv (.lit 0) hi (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
                        (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb),
                      Γ.afterLoopX sums b hi W Γb.blk
                        ((lastIf (atLeastOnce (.lit 0) hi) v (.lit 0) (Γ.trip sums b (.var kv) W)
                          Γb).map (Entry.last kv (.sub hi (.lit 1)))), n₁)
                  else none
            else none
  else none

/-- The call's rank lies below the ceiling at every parameter point: as polynomials, the
ceiling covers the rank and one more. -/
def rankOK (sg : GSum) (args : List IdxExpr) (δ : IdxExpr) : Bool :=
  Poly.le? (Core.Symbolic.norm (.add (sg.callRank args δ) (.lit 1))) (FormalRV.Core.Symbolic.norm C)

/-- The facts show a rank formal nonzero: one of them is, up to normal form, the bracket of the
arm `r ≠ 0` or of the else arm of `r = 0`. -/
def rankNZ (F : List Fact) (r : String) : Bool :=
  F.any fun f ↦ match f with
    | .nz e => decide (ce e = ce (bracket (.nonzero (.var r)))) ||
        decide (ce e = ce (.sub (.lit 1) (bracket (.isZero (.var r)))))
    | .range _ _ _ => false

/-- A self-call descends: the body's ceiling is the gadget's, whose depth is the rank formal,
and the actual for the rank formal is one less. -/
def selfRankOK (sg : GSum) (ri : RecInfo) (args : List IdxExpr) (δ : IdxExpr) : Bool :=
  decide (C = sg.ceiling) && decide (sg.depth = .var ri.rank) &&
    decide (ce ((IdxExpr.var ri.rank).subst (callSubst sg.params args δ)) =
      ce (.sub (.var ri.rank) (.lit 1)))

/-- The recurrence a call is a self-call of: the callee is recursive, the facts show its rank
formal nonzero and the call descends (R1's `lself_rank`). -/
def selfRec (sg : GSum) (args : List IdxExpr) (δ : IdxExpr) (F : List Fact) : Option RecInfo :=
  match sg.recur with
  | some ri => if rankNZ F ri.rank && selfRankOK C sg ri args δ then some ri else none
  | none => none

/-- A call: the callee's summary instantiated at the actuals (`Lower_layout.call`); a
recursive gadget's call of itself reserves its solved recurrence instead. -/
def deriveCall (g : String) (args : List IdxExpr) (δ : IdxExpr) (F : List Fact) (Γ : LState)
    (n : Nat) : Out :=
  match sums g with
  | none => none
  | some sg =>
      if decide (sg.params.length = args.length) && args.all srcFree && srcFree δ &&
          decide (sg.finish.mirror = Γ.mirror) then
        match selfRec C sg args δ F with
        | some ri =>
            some (.call g (callActuals fam args δ Γ.cur), Γ.afterSelfCall sg ri args δ, n + 1)
        | none =>
            if rankOK C sg args δ then
              some (.call g (callActuals fam args δ Γ.cur), Γ.afterCall sg args δ, n + 1)
            else none
      else none

/-- **L5 as a function.** -/
def derive : List Fact → LState → Nat → VProg → Out
  | _, Γ, n, .skip => some (.skip, Γ, n)
  | F, Γ, n, .seq a b =>
      deriveSeq (fun F Γ n ↦ derive F Γ n a) (fun F Γ n ↦ derive F Γ n b) F Γ n
  | F, Γ, n, .leaf l => deriveLeaf fam π nchecks F Γ n l
  | F, Γ, n, .guard s b => deriveGuard sums s b (fun F Γ n ↦ derive F Γ n b) F Γ n
  | F, Γ, n, .ite p a b =>
      deriveIte sums C p a b (fun F Γ n ↦ derive F Γ n a) (fun F Γ n ↦ derive F Γ n b) F Γ n
  | F, Γ, n, .forRange v lo hi b => deriveFor sums C v lo hi b (fun F Γ n ↦ derive F Γ n b) F Γ n
  | F, Γ, n, .forDown v hi b => deriveDown sums C v hi b (fun F Γ n ↦ derive F Γ n b) F Γ n
  | F, Γ, n, .call g args δ => deriveCall fam sums C g args δ F Γ n

/-! ## §4. Soundness -/

theorem not_mem_of_contains {l : List String} {x : String} (h : (!l.contains x) = true) :
    x ∉ l := by
  simpa using h

theorem sameValue_eval {a b : IdxExpr} (h : sameValue a b = true) (env : Env) :
    env.eval a = env.eval b := by
  simp only [sameValue, decide_eq_true_eq] at h
  rw [← eval_ce env a, ← eval_ce env b]
  exact NExpr.eval_eq_of_norm_eq _ _ h (env.vars ++ env.globals) env.arrays

theorem pitchOK_within {start stop W : Cursors} (h : pitchOK start stop W = true) (env : Env) :
    Cursors.Within env start stop W := by
  simp only [pitchOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨le_of_eq (sameValue_eval h1 env), le_of_eq (sameValue_eval h2 env),
    le_of_eq (sameValue_eval h3 env), le_of_eq (sameValue_eval h4 env)⟩

/-- A trip of exact width `w` is within the pitch `W` that bounds `w` over the binder's range. -/
theorem within_of_bound {start stop w W : Cursors} {env : Env} {v : String} {lo hi : IdxExpr}
    (hp : pitchOK start stop w = true) (hW : boundCursors v lo hi w = some W)
    (hlo : env.eval lo ≤ env.eval (.var v)) (hhi : env.eval (.var v) < env.eval hi) :
    Cursors.Within env start stop W := by
  obtain ⟨h1, h2, h3, h4⟩ := pitchOK_within hp env
  obtain ⟨b1, b2, b3, b4⟩ := boundCursors_sound hlo hhi hW
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem ce_lit_eval {e : IdxExpr} {c : Nat} (h : ce e = .lit c) (σ : VarEnv) (aenv : ArrEnv) :
    e.eval σ aenv = c := by
  have := Conv.ce_eval σ aenv e
  rw [h] at this
  exact this.symm

theorem rankOK_sound {sg : GSum} {args : List IdxExpr} {δ : IdxExpr}
    (h : rankOK C sg args δ = true) (env : Env) : env.eval (sg.callRank args δ) < env.eval C := by
  have := Poly.le?_sound (env.vars ++ env.globals) env.arrays _ _ h
  rw [FormalRV.Core.Symbolic.norm_eval, FormalRV.Core.Symbolic.norm_eval] at this
  simp only [NExpr.eval] at this
  show (sg.callRank args δ).eval (env.vars ++ env.globals) env.arrays <
    C.eval (env.vars ++ env.globals) env.arrays
  omega

theorem rankNZ_sound {F : List Fact} {r : String} (h : rankNZ F r = true) (env : Env)
    (hF : FactsHold env F) : env.eval (.var r) ≠ 0 := by
  obtain ⟨f, hf, hc⟩ := List.any_eq_true.mp h
  cases f with
  | range => simp at hc
  | nz e =>
      have he : env.eval e ≠ 0 := hF _ hf
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      intro h0
      apply he
      rw [← eval_ce]
      simp only [Env.eval] at h0 ⊢
      rcases hc with hc | hc
      · rw [hc, Conv.ce_eval, bracket_eval]
        simp only [GPred.eval, h0]
        rfl
      · rw [hc, Conv.ce_eval]
        show 1 - (bracket _).eval _ _ = 0
        rw [bracket_eval]
        simp only [GPred.eval, h0]
        rfl

theorem selfRankOK_sound {sg : GSum} {ri : RecInfo} {args : List IdxExpr} {δ : IdxExpr}
    (h : selfRankOK C sg ri args δ = true) (env : Env) (hr : env.eval (.var ri.rank) ≠ 0) :
    env.eval (sg.callRank args δ) < env.eval C := by
  simp only [selfRankOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hC, hd⟩, hs⟩ := h
  have h1 := congrArg env.eval hs
  rw [eval_ce, eval_ce] at h1
  have h2 : env.eval (sg.callRank args δ) =
      sg.rank + env.eval ((IdxExpr.var ri.rank).subst (callSubst sg.params args δ)) := by
    simp only [GSum.callRank, GSum.ceiling, hd]; rfl
  have h3 : env.eval C = sg.rank + env.eval (.var ri.rank) := by
    rw [hC]; simp only [GSum.ceiling, hd]; rfl
  have h4 : env.eval (.sub (.var ri.rank) (.lit 1)) = env.eval (.var ri.rank) - 1 := rfl
  omega

/-- A layout function lays out `v`: every result is a derivation. -/
def Sound (v : VProg) (r : Rec) : Prop :=
  ∀ F Γ n q Γ' n', r F Γ n = some (q, Γ', n') → Lays fam π nchecks sums C F Γ v q Γ'

theorem cCursors_evalEq (env : Env) (c : Cursors) : Cursors.EvalEq env c (cCursors c) :=
  ⟨(eval_ce env _).symm, (eval_ce env _).symm, (eval_ce env _).symm, (eval_ce env _).symm⟩

theorem deriveSeq_sound {a b : VProg} {ra rb : Rec} (ha : Sound fam π nchecks sums C a ra)
    (hb : Sound fam π nchecks sums C b rb) :
    Sound fam π nchecks sums C (.seq a b) (deriveSeq ra rb) := by
  intro F Γ n q Γ' n' h
  unfold deriveSeq at h
  split at h
  · cases h
  · rename_i qa Γ₁ n₁ h₁
    split at h
    · cases h
    · rename_i qb Γ₂ n₂ h₂
      cases h
      exact .seq (.conv (ha _ _ _ _ _ _ h₁) (fun env ↦ cCursors_evalEq env Γ₁.cur))
        (hb _ _ _ _ _ _ h₂)

theorem deriveBase_sound (l : VLeaf) :
    Sound fam π nchecks sums C (.leaf l) (fun F Γ n ↦ deriveBase fam π nchecks F Γ n l) := by
  intro F Γ n q Γ' n' h
  cases l with
  | measure ops dst =>
      simp only [deriveBase] at h
      split at h
      · cases h
      · rename_i target ht
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases h
          split
          · rename_i hm
            exact .measureStore _ _ ht hc.1 hc.2 (widthE_eval π nchecks target)
              (widthE_le_reserveE π nchecks target) hm
          · rename_i hm
            exact .measure _ _ ht hc.1 hc.2 (widthE_eval π nchecks target)
              (widthE_le_reserveE π nchecks target) hm
        · cases h
  | frame ops =>
      simp only [deriveBase] at h
      split at h
      · cases h
      · rename_i target ht
        split at h
        · rename_i hc
          cases h
          exact .frame ht hc
        · cases h
  | condFrame s ops =>
      simp only [deriveBase] at h
      split at h
      · cases h
      · rename_i target ht
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          split at h
          · rename_i hm
            cases h
            exact .condFrameSrc ht hc.1 hc.2 hm
          · split at h
            · cases h
            · rename_i band hread
              cases h
              exact .condFrame ht hc.1 hc.2 hread
        · cases h
  | prepare sp slot =>
      simp only [deriveBase] at h
      split at h
      · rename_i hs
        cases h
        exact .prepare hs
      · cases h
  | fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      simp only [deriveBase] at h
      split at h
      · cases h
      · rename_i w hw
        split_ifs at h with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcf, htf⟩, hfree⟩, hrec⟩, hdist⟩, hports⟩, hkind⟩, hw0⟩, hmir⟩ := hc
          cases h
          exact .fused _ _ _ _ hcf htf hfree hrec (by simpa only [Bool.and_eq_true] using hdist)
            (by simpa only [Bool.and_eq_true] using hports) hkind
            (widthE_eval π nchecks _) (widthE_eval π nchecks _)
            (widthE_le_reserveE π nchecks _) (widthE_le_reserveE π nchecks _) hw hw0 hmir
  | fusedH c t h₁ p h₂ =>
      simp only [deriveBase] at h
      split at h
      · cases h
      · rename_i w hw
        split_ifs at h with hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcf, htf⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hports⟩, hkind⟩, hw0⟩, hmir⟩ :=
          hc
        cases h
        exact .fusedH _ _ _ _ hcf htf hfree hpfree hrec hdist hports hkind
          (widthE_eval π nchecks _) (widthE_eval π nchecks _)
          (widthE_le_reserveE π nchecks _) (widthE_le_reserveE π nchecks _) hw hw0 hmir
  | fusedPair c t u p a₃ r₆ r₇ =>
      simp only [deriveBase] at h
      split at h
      · cases h
      · rename_i w hw
        split_ifs at h with hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcf, htf⟩, huf⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hkind⟩, hw0⟩, hmir⟩ := hc
        cases h
        exact .fusedPair _ _ _ _ hcf htf huf hfree hpfree hrec
          (by simpa only [Bool.and_eq_true] using hdist) hkind
          (widthE_eval π nchecks _) (widthE_eval π nchecks _)
          (widthE_le_reserveE π nchecks _) (widthE_le_reserveE π nchecks _) hw hw0 hmir
  | ccz a b c us ns =>
      simp only [deriveBase] at h
      split at h
      · cases h
      · rename_i wx hwx
        split at h
        · cases h
        · rename_i wz hwz
          split_ifs at h with hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haf, hbf⟩, hcf⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hkind⟩, hlen⟩, hwx0⟩,
            hwz0⟩, hmir⟩ := hc
          cases h
          exact .ccz _ haf hbf hcf hfree hpfree hrec hdist hkind hlen
            (fun t ↦ widthE_eval π nchecks t) (fun t ↦ widthE_le_reserveE π nchecks t) hwx hwz
            hwx0 hwz0 hmir
  | hadamard q xFirst h' =>
      simp only [deriveBase] at h
      split at h
      · cases h
      · rename_i w hw
        split_ifs at h with hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hqf, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hports⟩, hkind⟩, hw0⟩, hmir⟩ := hc
        cases h
        exact .hadamard _ _ _ _ _ _ hqf hfree hpfree hrec
          (by simpa only [Bool.and_eq_true] using hdist)
          (by simpa only [Bool.and_eq_true] using hports) hkind
          (widthE_eval π nchecks _) (widthE_eval π nchecks _) (widthE_eval π nchecks _)
          (widthE_le_reserveE π nchecks _) (widthE_le_reserveE π nchecks _)
          (widthE_le_reserveE π nchecks _) hw hw0 hmir
  | readout e kind dst =>
      simp only [deriveBase] at h
      split at h
      · rename_i f w ht hw
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          cases h
          split
          · rename_i hm
            exact .readoutStore ht hc.1.1 hc.1.2 hw hc.2 hm
          · rename_i hm
            exact .readout ht hc.1.1 hc.1.2 hw hc.2 hm
        · cases h
      · cases h
  | rotate ng ops exp magic al ah cl ch =>
      simp only [deriveBase] at h
      split at h
      · cases h
      · rename_i target ht
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases h
          exact .rotate ht hc.1 hc.2
        · cases h
  | toffoli => simp [deriveBase] at h

theorem deriveLeaves_sound : ∀ ls : List VLeaf,
    Sound fam π nchecks sums C (leavesV ls) (deriveLeaves fam π nchecks ls)
  | [] => by
      intro F Γ n q Γ₂ n₂ h
      simp only [deriveLeaves, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .skip
  | l :: ls => deriveSeq_sound fam π nchecks sums C (deriveBase_sound fam π nchecks sums C l)
      (deriveLeaves_sound ls)

theorem deriveToff_sound (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) :
    Sound fam π nchecks sums C (.leaf (.toffoli a b t pre x₁ us ns x₂ post))
      (deriveToff fam π nchecks a b t pre x₁ us ns x₂ post) := by
  intro F Γ n q Γ₂ n₂ h
  unfold deriveToff at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hkind⟩, hlen⟩, hmir⟩ := hc
  split at h
  · cases h
  · rename_i q₁ Γ₁ n₁ h₁
    cases h
    exact .toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir
      (deriveLeaves_sound fam π nchecks sums C _ _ _ _ _ _ _ h₁)

theorem deriveLeaf_sound (l : VLeaf) :
    Sound fam π nchecks sums C (.leaf l) (fun F Γ n ↦ deriveLeaf fam π nchecks F Γ n l) := by
  cases l with
  | toffoli a b t pre x₁ us ns x₂ post =>
    exact deriveToff_sound fam π nchecks sums C _ _ _ _ _ _ _ _ _
  | _ => exact deriveBase_sound fam π nchecks sums C _

theorem deriveGuard_sound {s : CSite} {b : VProg} {rb : Rec}
    (hb : Sound fam π nchecks sums C b rb) :
    Sound fam π nchecks sums C (.guard s b) (deriveGuard sums s b rb) := by
  intro F Γ n q Γ' n' h
  unfold deriveGuard at h
  split at h
  · rename_i hs
    split at h
    · rename_i hm
      split at h
      · cases h
      · rename_i q₁ Γ₁ n₁ h₁
        cases h
        exact .guardSrc hs hm (hb _ _ _ _ _ _ h₁)
    · split at h
      · cases h
      · rename_i band hread
        split at h
        · cases h
        · rename_i q₁ Γ₁ n₁ h₁
          cases h
          exact .guard hs hread (hb _ _ _ _ _ _ h₁)
  · cases h

theorem deriveBranch_sound {p : GPred} {a b : VProg} {ra rb : Rec}
    (ha : Sound fam π nchecks sums C a ra) (hb : Sound fam π nchecks sums C b rb) :
    Sound fam π nchecks sums C (.ite p a b) (deriveBranch sums C p a b ra rb) := by
  intro F Γ n q Γ' n' h
  unfold deriveBranch at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨hg, hgv⟩, hev⟩, hgvΓ⟩, hgvF⟩, hevF⟩, hgvC⟩, hevC⟩ := hc
    split at h
    · cases h
    · rename_i qa Γ₁ n₁ h₁
      split at h
      · rename_i hc₁
        simp only [Bool.and_eq_true] at hc₁
        split at h
        · cases h
        · rename_i qb Γ₂ n₂ h₂
          split at h
          · rename_i hc₂
            cases h
            exact .ite (bracket p) _ _ (bracket_eval p) hg hgv hev (not_mem_of_contains hgvΓ)
              (not_mem_of_contains hc₁.1) (not_mem_of_contains hgvF) (not_mem_of_contains hevF)
              (not_mem_of_contains hgvC) (not_mem_of_contains hevC) (ha _ _ _ _ _ _ h₁)
              (hb _ _ _ _ _ _ h₂) (not_mem_of_contains hc₁.2) (not_mem_of_contains hc₂)
          · cases h
      · cases h
  · cases h

theorem deriveIte_sound {p : GPred} {a b : VProg} {ra rb : Rec}
    (ha : Sound fam π nchecks sums C a ra) (hb : Sound fam π nchecks sums C b rb) :
    Sound fam π nchecks sums C (.ite p a b) (deriveIte sums C p a b ra rb) := by
  intro F Γ n q Γ' n' h
  unfold deriveIte at h
  split at h
  · rename_i h1
    exact .iteTrue (fun σ aenv ↦ by
      have := bracket_eval p σ aenv
      rw [ce_lit_eval h1] at this
      by_contra hne
      simp [hne] at this) (ha _ _ _ _ _ _ h)
  · split at h
    · rename_i h0
      exact .iteFalse (fun σ aenv ↦ by
        have := bracket_eval p σ aenv
        rw [ce_lit_eval h0] at this
        by_contra hne
        simp only [Bool.not_eq_false] at hne
        simp [hne] at this) (hb _ _ _ _ _ _ h)
    · exact deriveBranch_sound fam π nchecks sums C ha hb _ _ _ _ _ _ h

theorem finishFor_sound {v : String} {lo hi : IdxExpr} {b : VProg} {rb : Rec}
    (hb : Sound fam π nchecks sums C b rb) {F : List Fact} {Γ : LState} {n : Nat}
    {w W : Cursors} {ex : List Export} (hvd : v ≠ rvDatabase) (hlo : srcFree lo = true)
    (hhi : srcFree hi = true) (hvΓ : v ∉ Γ.freeVars) (hvlo : v ∉ lo.freeVars [])
    (hvhi : v ∉ hi.freeVars []) (hvW : v ∉ W.freeVars) (hvF : v ∉ factsFV F)
    (hvC : v ∉ C.freeVars []) (hbW : boundCursors v lo hi w = some W) {res : Out}
    (hres : ∀ qb Γb n₁, res = some (qb, Γb, n₁) →
      rb (.range v lo hi :: F) (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) n =
        some (qb, Γb, n₁))
    {q : Prog} {Γ' : LState} {n' : Nat}
    (h : finishFor sums v lo hi b Γ w W ex res = some (q, Γ', n')) :
    Lays fam π nchecks sums C F Γ (.forRange v lo hi b) q Γ' := by
  unfold finishFor at h
  split at h
  · cases h
  · rename_i qb Γb n₁
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      cases h
      exact .forRange W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC
        (hb _ _ _ _ _ _ (hres _ _ _ rfl)) hc.1.2 hc.2
        (fun env h1 h2 ↦ within_of_bound hc.1.1 hbW h1 h2) (atLeastOnce lo hi)
        (fun h env ↦ atLeastOnce_sound h env)
    · cases h

theorem deriveFor_sound {v : String} {lo hi : IdxExpr} {b : VProg} {rb : Rec}
    (hb : Sound fam π nchecks sums C b rb) :
    Sound fam π nchecks sums C (.forRange v lo hi b) (deriveFor sums C v lo hi b rb) := by
  intro F Γ n q Γ' n' h
  unfold deriveFor at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hvd⟩, hvΓ⟩, hvlo⟩, hvhi⟩, hvF⟩, hvC⟩ := hc
    split at h
    · cases h
    · rename_i w _
      split at h
      · cases h
      · rename_i W hbW
        split at h
        · rename_i hvW
          have hsnd : ∀ (ex : List Export) (res : Out),
              (∀ qb Γb n₁, res = some (qb, Γb, n₁) →
                rb (.range v lo hi :: F) (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) n =
                  some (qb, Γb, n₁)) → ∀ (q : Prog) (Γ' : LState) (n' : Nat),
              finishFor sums v lo hi b Γ w W ex res = some (q, Γ', n') →
                Lays fam π nchecks sums C F Γ (.forRange v lo hi b) q Γ' :=
            fun ex res hres q Γ' n' h' ↦
            finishFor_sound fam π nchecks sums C hb hvd hlo hhi (not_mem_of_contains hvΓ)
              (not_mem_of_contains hvlo) (not_mem_of_contains hvhi) (not_mem_of_contains hvW)
              (not_mem_of_contains hvF) (not_mem_of_contains hvC) hbW hres h'
          split at h
          · cases h
          · rename_i qb Γb n₁ h₀
            have hplain : ∀ qb' Γb' n₁', some (qb, Γb, n₁) = some (qb', Γb', n₁') →
                rb (.range v lo hi :: F) (Γ.tripX sums b (.sub (.var v) lo) W (famTrip [] lo v)) n =
                  some (qb', Γb', n₁') := fun _ _ _ he ↦ by rw [h₀, he]
            unfold deriveForBoth at h
            split at h
            · exact hsnd [] _ hplain _ _ _ h
            · split at h
              · rename_i r hr
                cases h
                exact hsnd _ _ (fun _ _ _ he ↦ he) _ _ _ hr
              · exact hsnd [] _ hplain _ _ _ h
        · cases h
  · cases h

theorem deriveDown_sound {v : String} {hi : IdxExpr} {b : VProg} {rb : Rec}
    (hb : Sound fam π nchecks sums C b rb) :
    Sound fam π nchecks sums C (.forDown v hi b) (deriveDown sums C v hi b rb) := by
  intro F Γ n q Γ' n' h
  unfold deriveDown at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhi, hvd⟩, hk⟩, hkhi⟩, hvhi⟩, hvk⟩, hvΓ⟩, hkΓ⟩, hvF⟩, hkF⟩, hvC⟩, hkC⟩ := hc
    split at h
    · cases h
    · rename_i w _
      split at h
      · cases h
      · rename_i W hbW
        split at h
        · rename_i hW
          simp only [Bool.and_eq_true] at hW
          split at h
          · cases h
          · rename_i qb Γb n₁ h₁
            split at h
            · rename_i hp
              cases h
              exact .forDown W hvd hk hhi (not_mem_of_contains hkhi) (not_mem_of_contains hvhi)
                hvk (not_mem_of_contains hvΓ) (not_mem_of_contains hkΓ) (not_mem_of_contains hW.1)
                (not_mem_of_contains hW.2) (not_mem_of_contains hvF) (not_mem_of_contains hkF)
                (not_mem_of_contains hvC) (not_mem_of_contains hkC) (hb _ _ _ _ _ _ h₁)
                (fun env h1 h2 ↦ within_of_bound hp hbW (Nat.zero_le _) (by omega))
                (atLeastOnce (.lit 0) hi)
                (fun h env ↦ by have := atLeastOnce_sound h env; simpa using this)
            · cases h
        · cases h
  · cases h

/-- **`derive` is sound**: every result is a derivation of the rules. -/
theorem derive_sound : ∀ v : VProg,
    Sound fam π nchecks sums C v (fun F Γ n ↦ derive fam π nchecks sums C F Γ n v)
  | .skip => by
      intro F Γ n q Γ' n' h
      simp only [derive, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .skip
  | .seq a b => by
      simp only [derive]
      exact deriveSeq_sound fam π nchecks sums C (derive_sound a) (derive_sound b)
  | .leaf l => by
      simp only [derive]
      exact deriveLeaf_sound fam π nchecks sums C l
  | .guard s b => by
      simp only [derive]
      exact deriveGuard_sound fam π nchecks sums C (derive_sound b)
  | .ite p a b => by
      simp only [derive]
      exact deriveIte_sound fam π nchecks sums C (derive_sound a) (derive_sound b)
  | .forRange v lo hi b => by
      simp only [derive]
      exact deriveFor_sound fam π nchecks sums C (derive_sound b)
  | .forDown v hi b => by
      simp only [derive]
      exact deriveDown_sound fam π nchecks sums C (derive_sound b)
  | .call g args δ => by
      intro F Γ n q Γ' n' h
      simp only [derive, deriveCall] at h
      split at h
      · cases h
      · rename_i sg hsg
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨hlen, hargs⟩, hδ⟩, hmir⟩ := hc
          split at h
          · rename_i ri hri
            cases h
            unfold selfRec at hri
            split at hri
            · rename_i ri' hrec
              split at hri
              · rename_i hok
                simp only [Option.some.injEq] at hri
                subst hri
                simp only [Bool.and_eq_true] at hok
                exact .selfCall hsg hrec hlen hargs hδ
                  (fun env hF ↦ selfRankOK_sound C hok.2 env (rankNZ_sound hok.1 env hF))
                  (fun env hF ↦ rankNZ_sound hok.1 env hF) hmir
              · cases hri
            · cases hri
          · split at h
            · rename_i hr
              cases h
              exact .call hsg hlen hargs hδ (fun env _ ↦ rankOK_sound C hr env) hmir
            · cases h
        · cases h

end FormalRV.Compile.Passes.Layout
