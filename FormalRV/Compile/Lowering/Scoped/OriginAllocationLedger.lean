import FormalRV.Compile.Lowering.Scoped.Port.ScopedPortRelocation

/-!
# Ledger of individual logical reservations

This module records individual logical reservations (`Reservation`), rather than one convex interval per
allocation depth, which permits interleaved allocations while retaining the separation that relocation needs.
`Covers`, `Separated` and `Imports` state coverage, separation and import placement, `reserve`, `move` and
`stages` update the ledger, and `covers_prepare`, `separated_prepare`, `imports_prepare`, `separated_move`,
`ceiling_move`, `covers_move` and `covers_stages` show the updates preserve them.
-/

namespace FormalRV.Compile.OriginAllocationLedger

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (Band LTarget CodeBlock)
open FormalRV.QParamPPM (PFactorS)
open TranslationValidation (Environment disjoint)
open ScopedPortRelocation (Export)

structure Reservation where
  depth : Nat
  band : Band

def Covers (env : Environment) (ledger : List Reservation) (ports : List Export) : Prop :=
  ∀ source patch depth, (⟨.prepared source patch, depth⟩ : Export) ∈ ports →
    ∃ r ∈ ledger, r.depth = depth ∧
      env.eval r.band.lo ≤ env.eval patch ∧ env.eval patch < env.eval r.band.hi

def Separated (env : Environment) (above : Nat) (ledger : List Reservation) : Prop :=
  ∀ a ∈ ledger, ∀ b ∈ ledger, a.depth ≠ b.depth →
    (above < a.depth ↔ above < b.depth) → disjoint (a.band.at env) (b.band.at env)

def Imports (env : Environment) (above : Nat) (base : IdxExpr)
    (ledger : List Reservation) : Prop :=
  ∀ r ∈ ledger, r.depth ≤ above → env.eval r.band.hi ≤ env.eval base

def reserve (depth : Nat) (next : IdxExpr) (count : Nat) : Reservation :=
  ⟨depth, ⟨next, .add next (.lit count)⟩⟩

theorem covers_prepare (env : Environment) (ledger : List Reservation) (ports : List Export)
    (covered : Covers env ledger ports) (depth : Nat) (certain : Bool)
    (source next : IdxExpr) (count : Nat) :
    Covers env (reserve depth next count :: ledger)
      (ScopedPortRelocation.prepare depth certain source next count ++ ports) := by
  intro s p d member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨rfl, lo, hi⟩ := ScopedPortRelocation.prepare_bounds env depth certain
      source next count s p d member
    exact ⟨reserve d next count, by simp, rfl, lo, hi⟩
  · obtain ⟨r, hr, hd, lo, hi⟩ := covered s p d member
    exact ⟨r, by simp [hr], hd, lo, hi⟩

theorem separated_prepare (env : Environment) (above : Nat) (ledger : List Reservation)
    (separated : Separated env above ledger) (depth : Nat) (next : IdxExpr) (count : Nat)
    (room : ∀ r ∈ ledger, (above < r.depth ↔ above < depth) →
      env.eval r.band.hi ≤ env.eval next) :
    Separated env above (reserve depth next count :: ledger) := by
  intro a ha b hb different region
  rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
  · exact False.elim (different rfl)
  · exact Or.inr (room b hb region.symm)
  · exact Or.inl (room a ha region)
  · exact separated a ha b hb different region

theorem imports_prepare (env : Environment) (above : Nat) (base : IdxExpr)
    (ledger : List Reservation) (imports : Imports env above base ledger)
    (depth : Nat) (next : IdxExpr) (count : Nat) (freshDepth : above < depth) :
    Imports env above base (reserve depth next count :: ledger) := by
  intro r member old
  rcases List.mem_cons.mp member with rfl | member
  · change depth ≤ above at old
    omega
  · exact imports r member old

theorem regions (env : Environment) (above : Nat) (ledger : List Reservation)
    (ports : List Export) (covered : Covers env ledger ports)
    (separated : Separated env above ledger) (target : LTarget)
    (origins : ∀ f ∈ target, f.lfam = "LogicalAncilla" →
      ∃ source, (⟨.prepared source f.patch, f.boundDepth⟩ : Export) ∈ ports) :
    LogicalRelocation.Regions env above target := by
  intro f hf g hg logical other region same
  obtain ⟨s, hs⟩ := origins f hf logical
  obtain ⟨t, ht⟩ := origins g hg other
  obtain ⟨a, ha, da, alo, ahi⟩ := covered s f.patch f.boundDepth hs
  obtain ⟨b, hb, db, blo, bhi⟩ := covered t g.patch g.boundDepth ht
  by_contra different
  have split := separated a ha b hb (by simpa [da, db] using! different)
    (by simpa [da, db] using! region)
  rcases split with left | right
  · change env.eval a.band.hi ≤ env.eval b.band.lo at left
    omega
  · change env.eval b.band.hi ≤ env.eval a.band.lo at right
    omega

theorem imported (env : Environment) (above : Nat) (base : IdxExpr)
    (ledger : List Reservation) (ports : List Export) (covered : Covers env ledger ports)
    (imports : Imports env above base ledger) (target : LTarget)
    (origins : ∀ f ∈ target, f.lfam = "LogicalAncilla" →
      ∃ source, (⟨.prepared source f.patch, f.boundDepth⟩ : Export) ∈ ports) :
    LogicalRelocation.ImportsBelow env above base target := by
  intro f member logical depth
  obtain ⟨s, hs⟩ := origins f member logical
  obtain ⟨r, hr, rd, _, hi⟩ := covered s f.patch f.boundDepth hs
  exact lt_of_lt_of_le hi (imports r hr (by simpa [rd] using! depth))

theorem relocation (code : CodeBlock) (dataFamily : String) (base offset : IdxExpr)
    (above : Nat) (env : Environment) (ports : List Export) (source : List PFactorS)
    (target : LTarget) (ledger : List Reservation)
    (data : dataFamily ≠ "LogicalAncilla")
    (accepted : source.mapM (ScopedPortRelocation.lower code dataFamily base ports) = .ok target)
    (covered : Covers env ledger ports) (separated : Separated env above ledger)
    (imports : Imports env above offset ledger) :
    source.mapM (ScopedPortRelocation.lower code dataFamily base
      (ports.map (ScopedPortRelocation.move offset above))) =
        .ok (LogicalRelocation.target offset above target) ∧
      (TranslationValidation.parents env (LogicalRelocation.target offset above target)).length =
        env.eval (ScopedParentCount.count [] target) := by
  have origins := ScopedPortRelocation.list_origins code dataFamily base ports source target
    data accepted
  constructor
  · rw [ScopedPortRelocation.list_move, accepted]
    rfl
  · exact (LogicalRelocation.exact_parents env above offset target
      (regions env above ledger ports covered separated target origins)
      (imported env above offset ledger ports covered imports target origins)).symm

def move (base : IdxExpr) (above : Nat) (r : Reservation) : Reservation :=
  if above < r.depth then
    { r with band := ⟨.add base r.band.lo, .add base r.band.hi⟩ }
  else r

theorem move_depth (base : IdxExpr) (above : Nat) (r : Reservation) :
    (move base above r).depth = r.depth := by unfold move; split <;> rfl

/-- Once the local region is placed after the imports, all origins are separated, independent
of the next lexical cutoff. This includes gaps and multiple reservations at the same depth. -/
theorem separated_move (env : Environment) (base : IdxExpr) (above nextAbove : Nat)
    (ledger : List Reservation) (separated : Separated env above ledger)
    (imports : Imports env above base ledger) :
    Separated env nextAbove (ledger.map (move base above)) := by
  intro a ha b hb different _
  obtain ⟨a, originalA, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, originalB, rfl⟩ := List.mem_map.mp hb
  simp only [move_depth] at different
  by_cases sa : above < a.depth <;> by_cases sb : above < b.depth
  · have old := separated a originalA b originalB different (by simp [sa, sb])
    simp only [move, sa, sb, ↓reduceIte, Band.at, Environment.eval, nexpr_eval, disjoint] at *
    omega
  · have old := imports b originalB (by omega)
    apply Or.inr
    simp only [move, sa, sb, ↓reduceIte, Band.at]
    change env.eval b.band.hi ≤ env.eval base + env.eval a.band.lo
    omega
  · have old := imports a originalA (by omega)
    apply Or.inl
    simp only [move, sa, sb, ↓reduceIte, Band.at]
    change env.eval a.band.hi ≤ env.eval base + env.eval b.band.lo
    omega
  · simpa only [move, sa, sb, ↓reduceIte] using!
      separated a originalA b originalB different (by simp [sa, sb])

theorem ceiling_move (env : Environment) (base next : IdxExpr) (above : Nat)
    (ledger : List Reservation) (imports : Imports env above base ledger)
    (room : ∀ r ∈ ledger, above < r.depth → env.eval r.band.hi ≤ env.eval next) :
    ∀ r ∈ ledger.map (move base above), env.eval r.band.hi ≤ env.eval (.add base next) := by
  intro r member
  obtain ⟨r, original, rfl⟩ := List.mem_map.mp member
  by_cases shifted : above < r.depth
  · have old := room r original shifted
    simp only [move, shifted, ↓reduceIte]
    change env.eval base + env.eval r.band.hi ≤ env.eval base + env.eval next
    omega
  · have old := imports r original (by omega)
    simp only [move, shifted, ↓reduceIte]
    change env.eval r.band.hi ≤ env.eval base + env.eval next
    omega

theorem covers_move (env : Environment) (base : IdxExpr) (above : Nat)
    (ledger : List Reservation) (ports : List Export) (covered : Covers env ledger ports) :
    Covers env (ledger.map (move base above))
      (ports.map (ScopedPortRelocation.move base above)) := by
  intro source patch depth member
  obtain ⟨port, hp, same⟩ := List.mem_map.mp member
  obtain ⟨entry, origin⟩ := port
  cases entry with
  | barrier index => cases same
  | prepared s p =>
      have eqDepth : origin = depth := congrArg Export.depth same
      have eqEntry := congrArg Export.entry same
      dsimp [ScopedPortRelocation.move] at eqEntry
      have eqPatch : (ScopedPortRelocation.movePair base above (p, origin)).1 = patch := by
        exact (SymbolicPorts.Export.prepared.inj eqEntry).2
      obtain ⟨r, hr, rd, lo, hi⟩ := covered s p origin hp
      refine ⟨move base above r, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_, ?_⟩
      · unfold move
        split <;> exact rd.trans eqDepth
      · rw [← eqPatch]
        by_cases shifted : above < origin <;>
          simp only [move, rd, shifted, ↓reduceIte, ScopedPortRelocation.movePair,
            Environment.eval, nexpr_eval] at lo hi ⊢ <;> omega

def stages : List (IdxExpr × Nat) → List Reservation → List Reservation
  | [], ledger => ledger
  | (base, above) :: rest, ledger => stages rest (ledger.map (move base above))

theorem covers_stages (env : Environment) (shifts : List (IdxExpr × Nat))
    (ledger : List Reservation) (ports : List Export) (covered : Covers env ledger ports) :
    Covers env (stages shifts ledger) (ScopedPortRelocation.stages shifts ports) := by
  induction shifts generalizing ledger ports with
  | nil => exact covered
  | cons shift rest ih =>
      exact ih _ _ (covers_move env shift.1 shift.2 ledger ports covered)

#verify_clean covers_prepare
#verify_clean separated_prepare
#verify_clean imports_prepare
#verify_clean regions
#verify_clean imported
#verify_clean relocation
#verify_clean move_depth
#verify_clean separated_move
#verify_clean ceiling_move
#verify_clean covers_move
#verify_clean covers_stages

end FormalRV.Compile.OriginAllocationLedger
