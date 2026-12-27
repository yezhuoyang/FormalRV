import FormalRV.Compile.Passes.Layout.LayoutDerive
import FormalRV.Compile.Passes.Layout.LayoutSimM

/-!
# L5 over a family table as a function

The multi-family form of `FormalRV/Compile/Passes/Layout/LayoutDerive.lean`: the same lemmas over a family table.

`derive fams π ck sums C` lays a VQEC program out over several families.  A surgery's width is
its rounds times the checks of its distinct parent blocks, each counted by its family
(`checksE`, OCaml's `Qec_families.weighted_slots`); its reservation is the width when the check
count is a literal, else every factor's checks.  `derive_sound`: every result is a derivation
of `LayoutM.Lays`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Symbolic (NExpr Poly)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase
  toffPorts toffRecords toffVLeaves toffV leavesV)
open FormalRV.Compile.Passes.QecSemantics (surgeryBlock parentBlocks Env)
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.Compile.Passes.Layout

/-! ## §1. Counting distinct parent blocks -/

/-- The checks of the list elements not seen before, each counted by its family. -/
def firstSum (ck : String → Nat) : List (String × Nat) → List (String × Nat) → Nat
  | _, [] => 0
  | S, r :: R => (if S.contains r then 0 else ck r.1) + firstSum ck (r :: S) R

theorem firstSum_le (ck : String → Nat) :
    ∀ (S R : List (String × Nat)), firstSum ck S R ≤ (R.map fun r ↦ ck r.1).sum
  | _, [] => le_refl _
  | S, r :: R => by
      have := firstSum_le ck (r :: S) R
      simp only [firstSum, List.map_cons, List.sum_cons]
      split <;> omega

theorem firstSum_eq (ck : String → Nat) :
    ∀ (S R : List (String × Nat)),
      firstSum ck S R = cksum ck (R.filter (fun x ↦ !S.contains x)).eraseDups
  | _, [] => rfl
  | S, r :: R => by
      simp only [firstSum]
      rw [firstSum_eq ck (r :: S) R]
      by_cases hr : S.contains r = true
      · have hrm : r ∈ S := by simpa using! hr
        rw [ite_eq_left hr, Nat.zero_add, List.filter_cons, ite_eq_right (by simp [hrm])]
        congr 2
        apply List.filter_congr
        intro x _
        by_cases hx : x = r
        · subst hx; simp [hrm]
        · simp [hx]
      · rw [ite_eq_right hr, List.filter_cons, ite_eq_left (by simpa using! hr), List.eraseDups_cons,
          cksum_cons, List.filter_filter]
        congr 3
        apply List.filter_congr
        intro x _
        simp only [List.contains_cons, Bool.not_or]

/-- R1's weighted parent slots (`Qec_families.weighted_slots`): each factor that names a block
no earlier factor names contributes its family's checks. -/
def checksE (ck : String → Nat) : List LFactor → LTarget → IdxExpr → IdxExpr
  | _, [], acc => acc
  | seen, f :: rest, acc =>
      checksE ck (f :: seen) rest (.add acc (.mul (firstE f seen) (.lit (ck f.lfam))))

theorem eval_checksE (ck : String → Nat) (env : Env) :
    ∀ (seen rest : List LFactor) (acc : IdxExpr),
      env.eval (checksE ck seen rest acc) =
        env.eval acc + firstSum ck (seen.map (blockKey env)) (rest.map (blockKey env))
  | _, [], acc => by simp [checksE, firstSum]
  | seen, f :: rest, acc => by
      have hk : (blockKey env f).1 = f.lfam := rfl
      rw [checksE, eval_checksE ck env (f :: seen) rest, Env.eval_add, Env.eval_mul, firstE,
        eval_foldl_firstStep, List.map_cons, List.map_cons, firstSum, hk]
      split <;> simp [Env.eval_lit]; omega

/-- The checks of a target's distinct parent blocks, as an expression. -/
theorem eval_checksE_target (ck : String → Nat) (env : Env) (t : LTarget) :
    env.eval (checksE ck [] t (.lit 0)) = cksum ck (parentBlocks (env.target t)) := by
  rw [eval_checksE, List.map_nil, firstSum_eq]
  have hf : (t.map (blockKey env)).filter (fun x ↦ !([] : List (String × Nat)).contains x) =
      t.map (blockKey env) := by simp
  rw [hf]
  simp only [parentBlocks, Env.target, List.map_map, List.map_nil, Env.eval_lit, Nat.zero_add]
  rfl

/-- The syndrome width of a measurement: its rounds times the checks of its parent blocks. -/
def widthE (π : ProtocolM) (ck : String → Nat) (t : LTarget) : IdxExpr :=
  .mul (.lit (π.at t).rounds) (checksE ck [] t (.lit 0))

/-- The reservation: the width when the check count is a literal, else every factor's checks. -/
def reserveE (π : ProtocolM) (ck : String → Nat) (t : LTarget) : IdxExpr :=
  match ce (checksE ck [] t (.lit 0)) with
  | .lit _ => widthE π ck t
  | _ => .lit ((π.at t).rounds * (t.map fun f ↦ ck f.lfam).sum)

theorem widthE_eval (π : ProtocolM) (ck : String → Nat) (t : LTarget) (env : Env) :
    env.eval (widthE π ck t) = (π.at t).rounds * cksum ck (parentBlocks (env.target t)) := by
  rw [widthE, Env.eval_mul, eval_checksE_target, Env.eval_lit]

theorem widthE_le_reserveE (π : ProtocolM) (ck : String → Nat) (t : LTarget) (env : Env) :
    env.eval (widthE π ck t) ≤ env.eval (reserveE π ck t) := by
  unfold reserveE
  split
  · exact le_refl _
  · rw [widthE, Env.eval_mul, eval_checksE, Env.eval_lit, Env.eval_lit, Env.eval_lit,
      Nat.zero_add]
    apply Nat.mul_le_mul_left
    have h := firstSum_le ck (([] : List LFactor).map (blockKey env)) (t.map (blockKey env))
    rw [List.map_map] at h
    exact h

/-! ## §3. The layout function -/

variable (fams : List String) (π : ProtocolM) (ck : String → Nat) (sums : String → Option GSum)
  (C : IdxExpr)

def deriveBase (F : List Fact) (Γ : LState) (n : Nat) : VLeaf → Out
  | .measure ops dst =>
      match portTargetM fams Γ.ports ops with
      | none => none
      | some target =>
          if opsFree ops && srcFree dst.idx then
            some (if dst.reg ∈ Γ.mirror then
                .seq (surgeryBlock target (Γ.cur.merged (π.at target) target Γ.blk) (.lit (π.at target).rounds)
                    (Γ.cur.syndrome (widthE π ck target))
                    (Γ.cur.parent (π.at target) (widthE π ck target)))
                  (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector (π.at target)) 0)))
              else surgeryBlock target (Γ.cur.merged (π.at target) target Γ.blk) (.lit (π.at target).rounds)
                (Γ.cur.syndrome (widthE π ck target))
                (Γ.cur.parent (π.at target) (widthE π ck target)),
              { cur := Γ.cur.advance (π.at target) (reserveE π ck target)
                recs := .bound dst (Γ.cur.selector (π.at target)) :: Γ.recs, ports := Γ.ports
                blk := Γ.blk + 1, mirror := Γ.mirror }, n)
          else none
  | .frame ops =>
      match portTargetM fams Γ.ports ops with
      | none => none
      | some target => if opsFree ops then some (.stmt (.frame target), Γ, n) else none
  | .condFrame s ops =>
      match portTargetM fams Γ.ports ops with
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
      match portTargetM fams Γ.ports ops with
      | none => none
      | some target =>
          if opsFree ops && srcFree exp then
            some (.stmt (.ppmRot (Γ.cur.rotSpec π.base ng target exp magic al ah cl ch)),
              Γ.afterRot ah ch, n)
          else none
  | .readout e kind dst =>
      match portTargetM fams Γ.ports [.port e kind], π.base.readout kind with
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
      match π.base.readout .z with
      | none => none
      | some w =>
          if decide (c.lfam ∈ fams) && decide (t.lfam ∈ fams) &&
              opsFree [.data c, .data t, .port a₀ .z, .port a₁ .z, .port a₂ .z] &&
              [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ srcFree r.idx) &&
              (sdistinct r₀ r₁ && sdistinct r₂ r₃ && sdistinct r₄ r₅) &&
              (pdistinct a₀ a₁ && pdistinct a₀ a₂ && pdistinct a₁ a₂) &&
              decide (c.lkind = .z ∧ t.lkind = (match g with | .cx => .x | .cz => .z)) &&
              decide (0 < w) &&
              [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Γ.mirror.contains r.reg) then
            let t₁ : LTarget := [c, ancillaFactor Γ.cur.logical .z]
            let t₂ : LTarget := [ancillaFactor Γ.cur.logical .x, t]
            some (fusedBlockM (π.at t₁) (π.at t₂) c [t] Γ.cur Γ.blk (widthE π ck t₁) (reserveE π ck t₁)
                (widthE π ck t₂) (reserveE π ck t₂) w,
              Γ.afterFusedM (π.at t₁) (π.at t₂) (reserveE π ck t₁) (reserveE π ck t₂) w [a₀, a₁, a₂]
                [r₀, r₁, r₂, r₃, r₄, r₅], n)
          else none
  | .fusedH c t h₁ p h₂ =>
      match π.base.readout .z with
      | none => none
      | some w =>
          if decide (c.lfam ∈ fams) && decide (t.lfam ∈ fams) && opsFree [.data c, .data t] &&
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
            some (fusedBlockM (π.at t₁) (π.at t₂) c [t] Γ.cur Γ.blk (widthE π ck t₁) (reserveE π ck t₁)
                (widthE π ck t₂) (reserveE π ck t₂) w,
              Γ.afterFusedM (π.at t₁) (π.at t₂) (reserveE π ck t₁) (reserveE π ck t₂) w
                (h₁.ports ++ p.ports ++ h₂.ports) (h₁.records ++ p.records ++ h₂.records), n)
          else none
  | .fusedPair c t u p a₃ r₆ r₇ =>
      match π.base.readout .z with
      | none => none
      | some w =>
          if decide (c.lfam ∈ fams) && decide (t.lfam ∈ fams) && decide (u.lfam ∈ fams) &&
              opsFree [.data c, .data t, .data u] && (p.ports ++ [a₃]).all srcFree &&
              (p.records ++ [r₆, r₇]).all (fun r ↦ srcFree r.idx) &&
              (sdistinct p.r₀ p.r₁ && sdistinct p.r₂ p.r₃ && sdistinct p.r₄ p.r₅ &&
                sdistinct r₆ r₇) &&
              decide (c.lkind = .z ∧ t.lkind = .x ∧ u.lkind = .x) && decide (0 < w) &&
              (p.records ++ [r₆, r₇]).all (fun r ↦ !Γ.mirror.contains r.reg) then
            let t₁ : LTarget := [c, ancillaFactor Γ.cur.logical .z]
            let t₂ : LTarget := [ancillaFactor Γ.cur.logical .x, t, u]
            some (fusedBlockM (π.at t₁) (π.at t₂) c [t, u] Γ.cur Γ.blk (widthE π ck t₁) (reserveE π ck t₁)
                (widthE π ck t₂) (reserveE π ck t₂) w,
              Γ.afterFusedM (π.at t₁) (π.at t₂) (reserveE π ck t₁) (reserveE π ck t₂) w
                (p.ports ++ [a₃]) (p.records ++ [r₆, r₇]), n)
          else none
  | .ccz a b c us ns =>
      match π.base.readout .x with
      | none => none
      | some wx =>
          match π.base.readout .z with
          | none => none
          | some wz =>
              if decide (a.lfam ∈ fams) && decide (b.lfam ∈ fams) && decide (c.lfam ∈ fams) &&
                  opsFree [.data a, .data b, .data c] && (cczPorts us ns).all srcFree &&
                  (cczRecords us ns).all (fun r ↦ srcFree r.idx) &&
                  sdistinctAll (cczRecords us ns) &&
                  decide (a.lkind = .z ∧ b.lkind = .z ∧ (c.lkind = .z ∨ c.lkind = .x)) &&
                  decide (us.length = 7 ∧ ns.length = 3) && decide (0 < wx) && decide (0 < wz) &&
                  (cczRecords us ns).all (fun r ↦ !Γ.mirror.contains r.reg) then
                let wd : LTarget → IdxExpr × IdxExpr :=
                  fun t ↦ (widthE π ck t, reserveE π ck t)
                some ((cczPlanM π.at wd a b c Γ.cur Γ.blk wx wz).1,
                  Γ.afterCczM π.at wd a b c wx wz (cczPorts us ns) (cczRecords us ns), n)
              else none
  | .hadamard q _ h =>
      match π.base.readout .z with
      | none => none
      | some w =>
          if decide (q.lfam ∈ fams) && opsFree [.data q] && h.ports.all srcFree &&
              h.records.all (fun r ↦ srcFree r.idx) &&
              (sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) &&
              (pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) &&
              decide (q.lkind = .z) && decide (0 < w) &&
              h.records.all (fun r ↦ !Γ.mirror.contains r.reg) then
            let t₁ : LTarget := [q.asX, ancillaFactor Γ.cur.logical .z]
            let t₂ : LTarget := [q]
            let t₃ : LTarget := [ancillaFactor Γ.cur.logical .x, q.asX]
            some (hadBlockM (π.at t₁) (π.at t₂) (π.at t₃) q Γ.cur Γ.blk (widthE π ck t₁) (reserveE π ck t₁)
                (widthE π ck t₂) (reserveE π ck t₂) (widthE π ck t₃)
                (reserveE π ck t₃) w,
              Γ.afterHadM (π.at t₁) (π.at t₂) (π.at t₃) (reserveE π ck t₁) (reserveE π ck t₂) (reserveE π ck t₃)
                w h.ports h.records, n)
          else none
  | .toffoli _ _ _ _ _ _ _ _ _ => none

/-- Leaves in sequence, laid out as `derive` lays out `leavesV`. -/
def deriveLeaves : List VLeaf → Rec
  | [] => fun _ Γ n ↦ some (.skip, Γ, n)
  | l :: ls => deriveSeq (fun F Γ n ↦ deriveBase fams π ck F Γ n l) (deriveLeaves ls)

/-- A-Toffoli: ppmc’s `CCX` pattern fused, laid out as its program `toffV` with the quarters'
ports the protocol reads out read out (`Readout.toffVR`); afterwards the pattern’s records are
barriers and its ports masks. -/
def deriveToff (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) (F : List Fact) (Γ : LState) (n : Nat) :
    Out :=
  if decide (a.lfam ∈ fams) && decide (b.lfam ∈ fams) && decide (t.lfam ∈ fams) &&
      opsFree [.data a, .data b, .data t] && (toffPorts pre x₁ us ns x₂ post).all srcFree &&
      (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ srcFree r.idx) &&
      sdistinctAll (toffRecords pre x₁ us ns x₂ post) &&
      decide (a.lkind = .z ∧ b.lkind = .z ∧ t.lkind = .z) &&
      decide (us.length = 7 ∧ ns.length = 3) &&
      (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ !Γ.mirror.contains r.reg) then
    match deriveLeaves fams π ck
        (Readout.readoutLeaves π.base.eligible.readout [] (toffVLeaves a b t pre x₁ us ns x₂ post)) F Γ n with
    | none => none
    | some (q, Γ₁, n₁) =>
        some (q, { Γ₁ with recs := (toffRecords pre x₁ us ns x₂ post).map .barrier ++ Γ.recs,
                            ports := (toffPorts pre x₁ us ns x₂ post).map .mask ++ Γ.ports }, n₁)
  else none

def deriveLeaf (F : List Fact) (Γ : LState) (n : Nat) : VLeaf → Out
  | .toffoli a b t pre x₁ us ns x₂ post => deriveToff fams π ck a b t pre x₁ us ns x₂ post F Γ n
  | l => deriveBase fams π ck F Γ n l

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
            some (.call g (callActualsM fams args δ Γ.cur), Γ.afterSelfCall sg ri args δ, n + 1)
        | none =>
            if rankOK C sg args δ then
              some (.call g (callActualsM fams args δ Γ.cur), Γ.afterCall sg args δ, n + 1)
            else none
      else none

/-- **L5 as a function.** -/
def derive : List Fact → LState → Nat → VProg → Out
  | _, Γ, n, .skip => some (.skip, Γ, n)
  | F, Γ, n, .seq a b =>
      deriveSeq (fun F Γ n ↦ derive F Γ n a) (fun F Γ n ↦ derive F Γ n b) F Γ n
  | F, Γ, n, .leaf l => deriveLeaf fams π ck F Γ n l
  | F, Γ, n, .guard s b => deriveGuard sums s b (fun F Γ n ↦ derive F Γ n b) F Γ n
  | F, Γ, n, .ite p a b =>
      deriveIte sums C p a b (fun F Γ n ↦ derive F Γ n a) (fun F Γ n ↦ derive F Γ n b) F Γ n
  | F, Γ, n, .forRange v lo hi b => deriveFor sums C v lo hi b (fun F Γ n ↦ derive F Γ n b) F Γ n
  | F, Γ, n, .forDown v hi b => deriveDown sums C v hi b (fun F Γ n ↦ derive F Γ n b) F Γ n
  | F, Γ, n, .call g args δ => deriveCall fams sums C g args δ F Γ n

/-! ## §4. Soundness -/

/-- A layout function lays out `v`: every result is a derivation. -/
def Sound (v : VProg) (r : Rec) : Prop :=
  ∀ F Γ n q Γ' n', r F Γ n = some (q, Γ', n') → Lays fams π ck sums C F Γ v q Γ'

theorem deriveSeq_sound {a b : VProg} {ra rb : Rec} (ha : Sound fams π ck sums C a ra)
    (hb : Sound fams π ck sums C b rb) :
    Sound fams π ck sums C (.seq a b) (deriveSeq ra rb) := by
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
    Sound fams π ck sums C (.leaf l) (fun F Γ n ↦ deriveBase fams π ck F Γ n l) := by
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
            exact .measureStore _ _ ht hc.1 hc.2 (widthE_eval π ck target)
              (widthE_le_reserveE π ck target) hm
          · rename_i hm
            exact .measure _ _ ht hc.1 hc.2 (widthE_eval π ck target)
              (widthE_le_reserveE π ck target) hm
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
          exact .fused _ _ _ _ hcf htf hfree hrec (by simpa only [Bool.and_eq_true] using! hdist)
            (by simpa only [Bool.and_eq_true] using! hports) hkind
            (widthE_eval π ck _) (widthE_eval π ck _)
            (widthE_le_reserveE π ck _) (widthE_le_reserveE π ck _) hw hw0 hmir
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
          (widthE_eval π ck _) (widthE_eval π ck _)
          (widthE_le_reserveE π ck _) (widthE_le_reserveE π ck _) hw hw0 hmir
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
          (by simpa only [Bool.and_eq_true] using! hdist) hkind
          (widthE_eval π ck _) (widthE_eval π ck _)
          (widthE_le_reserveE π ck _) (widthE_le_reserveE π ck _) hw hw0 hmir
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
            (fun t ↦ widthE_eval π ck t) (fun t ↦ widthE_le_reserveE π ck t) hwx hwz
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
          (by simpa only [Bool.and_eq_true] using! hdist)
          (by simpa only [Bool.and_eq_true] using! hports) hkind
          (widthE_eval π ck _) (widthE_eval π ck _) (widthE_eval π ck _)
          (widthE_le_reserveE π ck _) (widthE_le_reserveE π ck _)
          (widthE_le_reserveE π ck _) hw hw0 hmir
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
    Sound fams π ck sums C (leavesV ls) (deriveLeaves fams π ck ls)
  | [] => by
      intro F Γ n q Γ₂ n₂ h
      simp only [deriveLeaves, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .skip
  | l :: ls => deriveSeq_sound fams π ck sums C (deriveBase_sound fams π ck sums C l)
      (deriveLeaves_sound ls)

theorem deriveToff_sound (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) :
    Sound fams π ck sums C (.leaf (.toffoli a b t pre x₁ us ns x₂ post))
      (deriveToff fams π ck a b t pre x₁ us ns x₂ post) := by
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
      (deriveLeaves_sound fams π ck sums C _ _ _ _ _ _ _ h₁)

theorem deriveLeaf_sound (l : VLeaf) :
    Sound fams π ck sums C (.leaf l) (fun F Γ n ↦ deriveLeaf fams π ck F Γ n l) := by
  cases l with
  | toffoli a b t pre x₁ us ns x₂ post => exact deriveToff_sound fams π ck sums C _ _ _ _ _ _ _ _ _
  | _ => exact deriveBase_sound fams π ck sums C _

theorem deriveGuard_sound {s : CSite} {b : VProg} {rb : Rec}
    (hb : Sound fams π ck sums C b rb) :
    Sound fams π ck sums C (.guard s b) (deriveGuard sums s b rb) := by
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
    (ha : Sound fams π ck sums C a ra) (hb : Sound fams π ck sums C b rb) :
    Sound fams π ck sums C (.ite p a b) (deriveBranch sums C p a b ra rb) := by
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
    (ha : Sound fams π ck sums C a ra) (hb : Sound fams π ck sums C b rb) :
    Sound fams π ck sums C (.ite p a b) (deriveIte sums C p a b ra rb) := by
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
    · exact deriveBranch_sound fams π ck sums C ha hb _ _ _ _ _ _ h

theorem finishFor_sound {v : String} {lo hi : IdxExpr} {b : VProg} {rb : Rec}
    (hb : Sound fams π ck sums C b rb) {F : List Fact} {Γ : LState} {n : Nat}
    {w W : Cursors} {ex : List Export} (hvd : v ≠ rvDatabase) (hlo : srcFree lo = true)
    (hhi : srcFree hi = true) (hvΓ : v ∉ Γ.freeVars) (hvlo : v ∉ lo.freeVars [])
    (hvhi : v ∉ hi.freeVars []) (hvW : v ∉ W.freeVars) (hvF : v ∉ factsFV F)
    (hvC : v ∉ C.freeVars []) (hbW : boundCursors v lo hi w = some W) {res : Out}
    (hres : ∀ qb Γb n₁, res = some (qb, Γb, n₁) →
      rb (.range v lo hi :: F) (Γ.tripX sums b (.sub (.var v) lo) W (famTrip ex lo v)) n =
        some (qb, Γb, n₁))
    {q : Prog} {Γ' : LState} {n' : Nat}
    (h : finishFor sums v lo hi b Γ w W ex res = some (q, Γ', n')) :
    Lays fams π ck sums C F Γ (.forRange v lo hi b) q Γ' := by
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
    (hb : Sound fams π ck sums C b rb) :
    Sound fams π ck sums C (.forRange v lo hi b) (deriveFor sums C v lo hi b rb) := by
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
                Lays fams π ck sums C F Γ (.forRange v lo hi b) q Γ' :=
            fun ex res hres q Γ' n' h' ↦
            finishFor_sound fams π ck sums C hb hvd hlo hhi (not_mem_of_contains hvΓ)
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
    (hb : Sound fams π ck sums C b rb) :
    Sound fams π ck sums C (.forDown v hi b) (deriveDown sums C v hi b rb) := by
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
                (fun h env ↦ by have := atLeastOnce_sound h env; simpa using! this)
            · cases h
        · cases h
  · cases h

/-- **`derive` is sound**: every result is a derivation of the rules. -/
theorem derive_sound : ∀ v : VProg,
    Sound fams π ck sums C v (fun F Γ n ↦ derive fams π ck sums C F Γ n v)
  | .skip => by
      intro F Γ n q Γ' n' h
      simp only [derive, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .skip
  | .seq a b => by
      simp only [derive]
      exact deriveSeq_sound fams π ck sums C (derive_sound a) (derive_sound b)
  | .leaf l => by
      simp only [derive]
      exact deriveLeaf_sound fams π ck sums C l
  | .guard s b => by
      simp only [derive]
      exact deriveGuard_sound fams π ck sums C (derive_sound b)
  | .ite p a b => by
      simp only [derive]
      exact deriveIte_sound fams π ck sums C (derive_sound a) (derive_sound b)
  | .forRange v lo hi b => by
      simp only [derive]
      exact deriveFor_sound fams π ck sums C (derive_sound b)
  | .forDown v hi b => by
      simp only [derive]
      exact deriveDown_sound fams π ck sums C (derive_sound b)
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

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean widthE_eval
open FormalRV.Compile.Passes.LayoutM in
#verify_clean widthE_le_reserveE
open FormalRV.Compile.Passes.LayoutM in
#verify_clean derive_sound
